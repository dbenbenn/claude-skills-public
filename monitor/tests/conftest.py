"""Shared test setup for the monitor skill: puts monitor.py and section.py on the path."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


# No test may push to the real ntfy topic. 2026-12-16 14:41: test_step_adds_quota_and_costs ran monitor.step, whose
# _ha_push thread read ~/.config/monitor/ntfy-topic and sent "Home Assistant not answering. No answer since 01:22 ()"
# (epoch 1360 in CET) to dbenbenn's phone. Set for the whole session and never restored: that push runs in a daemon
# thread that can outlive its test, so a per-test monkeypatch would race it.
import energy  # noqa: E402
energy.NTFY_TOPIC_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'no-such-ntfy-topic')
