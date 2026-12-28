"""Peak memory of a running Lean from its /proc entries, for `localcheck.run_lean(peaks=...)`. remotelean sends this
file's text to the other machine too: standard library only.

ru_maxrss is the peak of private + mapped memory resident at one moment. While the machine is short of memory the
kernel drops mapped .olean pages, so a run that maps 8.0 GB while importing and grows its private memory afterwards
shows too little (q685 2026-12-28: a definition with 5,615 MiB private and 8,091 mapped peaked at 11,778 MiB, 1,928
too low; of 5,890 modules 62 read 200 to 2,760 MiB too low). Lean maps its imports in the first seconds and keeps them, so
peak private + peak mapped, each taken by itself, is what the run needs with memory to spare: on 1,511 modules built without
loss it was within 45 MiB of ru_maxrss. (Not the SIZE of the mapped files: Lean touches 57-78% of that.)"""
import os
import time


def tree(pid):
    """pid and its descendants (`lake env lean` keeps lake as the parent; /proc/PID/task/*/children is not in every kernel)."""
    kids = {}
    for d in os.listdir('/proc'):
        if d.isdigit():
            try:
                with open('/proc/%s/stat' % d) as f:
                    kids.setdefault(int(f.read().rsplit(')', 1)[1].split()[1]), []).append(int(d))
            except (OSError, IndexError, ValueError):
                pass
    out = [pid]
    for x in out:
        out += kids.get(x, [])
    return out


def memory(pid):
    """(private incl. swapped out, mapped incl. files on a tmpfs) KiB of a process now, or None."""
    v = {}
    try:
        with open('/proc/%d/status' % pid) as f:
            for l in f:
                k, _, r = l.partition(':')
                if k in ('RssAnon', 'VmSwap', 'RssFile', 'RssShmem'):
                    v[k] = int(r.split()[0])
    except (OSError, ValueError, IndexError):
        return None
    return (v['RssAnon'] + v.get('VmSwap', 0), v['RssFile'] + v.get('RssShmem', 0)) if 'RssAnon' in v and 'RssFile' in v else None


def watch(pid, stop, peaks, every=0.25):
    """Until the event `stop`: peaks['private'], peaks['mapped'] (MiB) of the one process under `pid` whose sum is highest."""
    top, pids, looked, start = {}, [pid], 0, time.monotonic()
    while True:
        now = time.monotonic()
        if now - looked > (0.5 if now - start < 10 else 5):     # reads all of /proc (8 ms): often only while Lean starts
            pids, looked = tree(pid), now
        for p in pids:
            m = memory(p)
            if m:
                a, b = top.get(p, (0, 0))
                top[p] = (max(a, m[0]), max(b, m[1]))
        if top:
            a, b = max(top.values(), key=sum)
            peaks.update(private=a // 1024, mapped=b // 1024)
        if stop.wait(every):
            return
