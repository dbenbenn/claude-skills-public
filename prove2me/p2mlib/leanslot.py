"""Keep one lean-cap slot over many small compiles, one at a time in it, as `lake build` does.

A module build that queues for a slot per module waits longer than it compiles: q895 (5,642 modules of ~6 s) waited
about 11 min for each of its ten places on a full box, one module a minute. A Slot is one place in the queue; the
commands run in it one after another, inside lean.slice, under one `lake env` (so its start-up is paid once too)."""
import json
import os
import subprocess
import time

WORKER = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'slotworker', 'leaninfo')
KEEP = 3600          # seconds a slot is kept before it goes back to the queue: other work gets its turn
PASS_ENV = ('LEAN_NUM_THREADS',)


class SlotLost(RuntimeError):
    pass


class Slot:
    def __init__(self, ws, keep=KEEP, start=('lake', 'env', WORKER)):
        self.ws, self.keep, self.start = ws, keep, list(start)
        self.p, self.t0, self.used = None, 0.0, 0.0

    def open(self):
        self.p = subprocess.Popen(self.start, cwd=self.ws, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self._read()                      # answers once the slot is held
        self.t0 = self.used = time.monotonic()

    def _read(self):
        line = self.p.stdout.readline()
        if not line:
            rc = self.p.wait()
            self.p = None
            raise SlotLost('the slot worker ended (exit %s)' % rc)
        return json.loads(line)

    def run(self, args, cwd=None, env=None, **_):
        """subprocess.run(args, capture_output=True, text=True) inside the slot. `timeout` is not taken: bound the
        command itself with GNU timeout, which then counts no time in the queue."""
        args = list(args)
        for i in range(len(args) - 1):
            if args[i:i + 2] == ['lake', 'env']:       # the worker already runs under it
                del args[i:i + 2]
                break
        if self.p and time.monotonic() - self.t0 > self.keep:
            self.close()
        if not self.p:
            self.open()
        req = {'args': args, 'cwd': cwd or self.ws, 'env': {k: env[k] for k in PASS_ENV if env and k in env}}
        try:
            self.p.stdin.write(json.dumps(req) + '\n')
            self.p.stdin.flush()
        except BrokenPipeError:
            self.p.wait()
            self.p = None
            raise SlotLost('the slot worker is gone')
        r = self._read()
        self.used = time.monotonic()
        return subprocess.CompletedProcess(args, r['rc'], r['out'], r['err'])

    def close(self):
        if self.p:
            self.p.stdin.close()
            self.p.stdout.close()
            self.p.wait()
            self.p = None
