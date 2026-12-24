import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from p2mlib import leanslot


def slot(tmp_path, **kw):
    return leanslot.Slot(str(tmp_path), start=[sys.executable, leanslot.WORKER], **kw)


def test_commands_share_one_worker_and_lake_env_is_dropped(tmp_path):
    s = slot(tmp_path)
    a = s.run(['timeout', '9', 'lake', 'env', 'sh', '-c', 'echo $PPID $LEAN_NUM_THREADS; pwd; echo no >&2; exit 3'],
              env={'LEAN_NUM_THREADS': '1', 'OTHER': 'x'})
    pid = s.p.pid
    b = s.run(['sh', '-c', 'echo ok'])
    assert (a.returncode, a.stderr) == (3, 'no\n') and a.stdout.split('\n')[0].endswith(' 1')
    assert a.stdout.split('\n')[1] == str(tmp_path) and b.stdout == 'ok\n' and s.p.pid == pid
    s.close()
    assert s.p is None


def test_a_slot_held_too_long_goes_back_to_the_queue(tmp_path):
    s = slot(tmp_path, keep=-1)
    s.run(['true'])
    pid = s.p.pid
    s.run(['true'])
    assert s.p.pid != pid
    s.close()


def test_a_lost_worker_is_reported_and_replaced(tmp_path):
    s = slot(tmp_path)
    with pytest.raises(leanslot.SlotLost):
        s.run(['sh', '-c', 'kill -9 $PPID'])
    assert s.run(['true']).returncode == 0
    s.close()


def test_the_worker_name_makes_lean_cap_count_it():
    assert os.path.basename(leanslot.WORKER) == 'leaninfo' and os.access(leanslot.WORKER, os.X_OK)
