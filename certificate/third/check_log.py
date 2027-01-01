#!/usr/bin/env python3
"""check_log.py -- reads the log of a run of certificate3.py and says whether it is complete.

    python3 -B check_log.py [LOG]        default: run.log beside this file

Asked for: one line for every n from 3 to 100, none twice, no other line; failures=0 on each; on each the number
of inequalities (n-2)(n + floor((n-1)/2) n^2); 981248716 inequalities in all; on each a least quotient of value and
error bound that is a number greater than 1.  The program forms this quotient beside its decisions, in floating point,
so it is a cross check of failures=0.  The other quotient, the places and the seconds are not judged.
Exit code 0 if all of this holds, 1 otherwise.  certificate3.py itself ends with 0 also when an inequality fails."""
import math
import os
import re
import sys

LINE = re.compile(r"n=(\d+) inequalities=(\d+) failures=(\d+) least_value/radius=(\S+) least_value/sum\|terms\|=\S+ bits=\d+ seconds=[\d.]+")
TOTAL = 981248716


def check(text):
    wrong, seen, total = [], {}, 0
    for number, line in enumerate(text.splitlines(), 1):
        m = LINE.fullmatch(line)
        if not m:
            wrong.append("line %d is not a line of the run: %r" % (number, line[:60]))
            continue
        n, count, failures = map(int, m.groups()[:3])
        if n in seen:
            wrong.append("n=%d stands twice" % n)
        seen[n] = True
        total += count
        if not 3 <= n <= 100:
            wrong.append("n=%d is outside 3..100" % n)
        if count != (n - 2) * (n + (n - 1) // 2 * n * n):
            wrong.append("n=%d: %d inequalities, expected %d" % (n, count, (n - 2) * (n + (n - 1) // 2 * n * n)))
        if failures:
            wrong.append("n=%d: failures=%d" % (n, failures))
        try:
            quotient = float(m.group(4))
        except ValueError:
            quotient = math.nan
        if not 1 < quotient < math.inf:
            wrong.append("n=%d: least_value/radius=%s is not a number greater than 1" % (n, m.group(4)))
    wrong += ["n=%d is missing" % n for n in range(3, 101) if n not in seen]
    if total != TOTAL:
        wrong.append("%d inequalities in all, expected %d" % (total, TOTAL))
    return wrong, len(seen), total


if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "run.log")
    with open(path) as f:
        wrong, lines, total = check(f.read())
    for w in wrong:
        print("WRONG:", w)
    print("%d values of n, %d inequalities, %s" % (lines, total, "%d remark(s): NOT a complete run without failure" % len(wrong)
                                                   if wrong else "failures=0 on every line, every count right, every least quotient above 1"))
    sys.exit(1 if wrong else 0)
