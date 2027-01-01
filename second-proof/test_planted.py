# Test of the programs, not part of the proof.
# Plants one false comparison at a time and checks that the program stops.
# Every case runs with asserts on (optimize = 0) and off (optimize = 1, that is "python3 -O").
import contextlib
import io
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
failed = 0


def run(source, optimize):
    """Return (stopped, last output line)."""
    out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out):
            exec(compile(source, "program", "exec", optimize=optimize), {"__name__": "__main__"})
    except (SystemExit, AssertionError) as e:
        return True, (str(e) or "AssertionError")[:70]
    lines = out.getvalue().strip().split("\n")
    return False, lines[-1][:70]


def case(name, what, source, want=(True, True)):
    global failed
    got = [run(source, o) for o in (0, 1)]
    ok = tuple(g[0] for g in got) == want
    failed += not ok
    print("%-4s %-34s %-44s asserts on: %-52s off: %s" % (
        "ok" if ok else "BAD", name, what,
        ("stops, " if got[0][0] else "RUNS THROUGH, ")+got[0][1],
        ("stops, " if got[1][0] else "RUNS THROUGH, ")+got[1][1]), flush=True)


def planted(path, before, after):
    s = open(path).read()
    if s.count(before) != 1:
        raise SystemExit("%s: %r occurs %d times" % (path, before, s.count(before)))
    return s.replace(before, after)


print("Every planted fault must stop the run, with and without asserts.")
new = lambda p: os.path.join(here, p)
for p, before, after in [
        ("program_I.py", '> R(".35")', '> R(".375")'),
        ("program_I.py", '< R(".423")', '< R(".4207")'),
        ("program_II.py", 'S > R(".18")', 'S > R(".1898")'),
        ("program_II.py", '(1, ".36")', '(1, ".346")'),
        ("program_II.py", '(3, "1.3")', '(3, "1.09")'),
        ("program_II.py", '".65", ".22"', '".65", ".041"'),
        ("program_II.py", '".74", ".86"', '".74", ".728"'),
        ("program_III.py", '-R(".32")', '-R(".4145")'),
        ("program_III.py", '-R(".29")', '-R(".3193")'),
        ("program_III.py", 'R(".41")', 'R(".3968")'),
        ("program_V.py", 'ctx.prec = 320', 'ctx.prec = 40')]:
    case(p, "%s  ->  %s" % (before, after), planted(new(p), before, after))

# Program IV: for comparison number i move the cap to the value itself, less one part in 10^9.
src = open(new("program_IV.py")).read()
lines = len(re.findall(r" comparisons proved", src))
count = int(run(src, 0)[1].split()[2])
stops = 0
for i in range(count):
    s = src.replace("\ndef report(ok, place, what, left, sign, right):",
                    "\nserial = -1\n\n\ndef report(ok, place, what, left, sign, right):", 1)
    s = s.replace("    value, cap = R(value), R(cap)\n",
                  "    global serial\n    serial += 1\n    value, cap = R(value), R(cap)\n"
                  "    if serial == %d:\n        cap = value-abs(value)*R('1e-9')\n" % i, 1)
    s = s.replace('def eq(place, what, a, b):\n',
                  'def eq(place, what, a, b):\n    global serial\n    serial += 1\n'
                  '    if serial == %d:\n        b = Q(b)+Q(1, 10**9)\n' % i, 1)
    r = [run(s, o) for o in (0, 1)]
    good = all(x[0] and x[1].startswith("NOT PROVED") for x in r)
    stops += good
    if not good:
        failed += 1
        print("BAD  program_IV.py comparison %d: %s" % (i, r))
print("ok   program_IV.py: each of the %d comparisons made false in turn, %d stopped both runs" % (count, stops))

print("\n%s" % ("all as expected" if failed == 0 else "%d UNEXPECTED" % failed))
sys.exit(failed > 0)
