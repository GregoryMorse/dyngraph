"""One-pass mark-polynomial experiment for the filtered 0/1-label tower."""

from fractions import Fraction
import os
from pathlib import Path
import sys
import time

STAGE = Path(__file__).resolve().parent
REPO = STAGE.parents[1]
sys.path[:0] = [str(STAGE), str(REPO),
                str(REPO / "rfg_enum" / "probes")]

from rfg_enum import core
import ffd_colored_message_quotient as focus
import fiber2_colored_tower as tower

DEGREE_LIMIT = 0


class Poly:
    __slots__ = ("coeffs",)

    def __init__(self, coeffs):
        coeffs = tuple(coeffs[:DEGREE_LIMIT + 1])
        while coeffs and coeffs[-1] == 0:
            coeffs = coeffs[:-1]
        self.coeffs = coeffs

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Poly) else Poly((value,))

    def __hash__(self):
        return hash(self.coeffs)

    def __eq__(self, other):
        return (self.coeffs == other.coeffs if isinstance(other, Poly)
                else False)

    def __bool__(self):
        return bool(self.coeffs)

    def __add__(self, other):
        other = self.coerce(other)
        length = max(len(self.coeffs), len(other.coeffs))
        return Poly(tuple(
            (self.coeffs[i] if i < len(self.coeffs) else 0)
            + (other.coeffs[i] if i < len(other.coeffs) else 0)
            for i in range(length)))

    __radd__ = __add__

    def __mul__(self, other):
        other = self.coerce(other)
        if not self or not other:
            return Poly(())
        length = min(DEGREE_LIMIT + 1,
                     len(self.coeffs) + len(other.coeffs) - 1)
        out = [0] * length
        for i, a in enumerate(self.coeffs):
            for j, b in enumerate(other.coeffs):
                if i + j < length:
                    out[i + j] += a * b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, power):
        if not isinstance(power, int) or power < 0:
            return NotImplemented
        out = Poly((1,))
        base = self
        while power:
            if power & 1:
                out *= base
            base *= base
            power >>= 1
        return out

    def __divmod__(self, divisor):
        quotients = []
        remainder = []
        for coefficient in self.coeffs:
            q, r = divmod(coefficient, divisor)
            quotients.append(q)
            remainder.append(r)
        return Poly(quotients), (0 if not any(remainder)
                                 else tuple(remainder))

    def evaluate(self, value):
        total = 0
        for coefficient in reversed(self.coeffs):
            total = total * value + coefficient
        return total

    def __repr__(self):
        return "Poly(%s)" % (self.coeffs,)


def run(n, extra, validate=False):
    global DEGREE_LIMIT
    DEGREE_LIMIT = n - 1
    tower.DIRECT_FOCUS = True
    tower.ONE_LABEL_ONLY = True
    z = Poly((0, 1))
    started = time.perf_counter()
    value = tower.evaluate(n, z, extra=extra)
    assert isinstance(value, Poly), (n, extra, value)
    if validate:
        for node in (0, 1, -1):
            expected = core.count_labeled_core_fiber_optional_eval(
                n, extra, node)
            assert value.evaluate(node) == expected, (
                n, extra, node, value.evaluate(node), expected)
    signed = sum((Fraction(
        (-1) ** p * n * coefficient, p + 1)
        for p, coefficient in enumerate(value.coeffs) if p),
        Fraction(0))
    assert signed.denominator == 1, (n, extra, signed)
    print("POLY", n, extra, "degree", len(value.coeffs) - 1,
          "constant", value.evaluate(0), "signed", signed.numerator,
          "seconds",
          round(time.perf_counter() - started, 3), flush=True)
    print("FOCUS_CACHE", focus.asm_eligible_one_label.cache_info(),
          flush=True)
    return value, signed.numerator


if __name__ == "__main__":
    print("PID", os.getpid(), flush=True)
    if "--mass-orbit" in sys.argv:
        if "--validate" in sys.argv or int(sys.argv[2]) != 0:
            raise ValueError("--mass-orbit is for a zero-extra run")
        import ffd_mass_shape as mass
        focus.asm_eligible_one_label = mass.eligible_assembly
    if "--validate" in sys.argv:
        for width in range(3, 9):
            for extra_labels in (0, 1):
                run(width, extra_labels, validate=True)
    else:
        run(int(sys.argv[1]), int(sys.argv[2]))
