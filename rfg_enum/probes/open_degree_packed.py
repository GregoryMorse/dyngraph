"""Seven-integer specialization of two-label messages with one open bin."""

from open_degree_moment_quotient import message_for_bins

ZERO = (0, 0, 0, 0, 0, 0, 0)
UNIT = (1, 0, 0, 0, 0, 0, 0)


def settled_atom(degree):
    return (1, 3 ** degree, 0, 15 * 7 ** degree, 0, 0, 0)


def open_atom(degree):
    return (1, 0, 3 ** degree, 0, 0, 15 * 7 ** degree, 0)


def mul(a, b):
    am, aS, aO, aSS, aSO, aOS, aOD = a
    bm, bS, bO, bSS, bSO, bOS, bOD = b
    return (
        am * bm,
        aS * bm + am * bS,
        aO * bm + am * bO,
        aSS * bm + am * bSS + 2 * aS * bS,
        aSO * bm + am * bSO + aS * bO + aO * bS,
        aOS * bm + am * bOS,
        aOD * bm + am * bOD + 2 * aO * bO,
    )


def asm_atom(degrees_with_rflag):
    out = UNIT
    for degree, rf in degrees_with_rflag:
        out = mul(out, open_atom(degree) if rf
                  else settled_atom(degree))
    return out


def from_generic(msg):
    return (
        msg.get((-1, -1, False), 0),
        msg.get((0, -1, False), 0),
        msg.get((1, -1, False), 0),
        msg.get((0, 0, False), 0),
        msg.get((0, 1, False), 0),
        msg.get((1, 1, True), 0),
        msg.get((1, 1, False), 0),
    )


def to_generic(packed):
    keys = ((-1, -1, False), (0, -1, False), (1, -1, False),
            (0, 0, False), (0, 1, False),
            (1, 1, True), (1, 1, False))
    out = {key: value for key, value in zip(keys, packed) if value}
    for first, mirrored in (
            ((0, -1, False), (-1, 0, False)),
            ((1, -1, False), (-1, 1, False)),
            ((0, 1, False), (1, 0, False))):
        if first in out:
            out[mirrored] = out[first]
    return out


def verify():
    from itertools import product
    cases = 0
    for n in range(7):
        for pairs in product(product(range(3), (False, True)), repeat=n):
            direct = asm_atom(pairs)
            opened = tuple(d for d, rf in pairs if rf)
            settled = tuple(d for d, rf in pairs if not rf)
            reference = from_generic(message_for_bins((opened,), settled))
            assert direct == reference, pairs
            assert to_generic(direct) == message_for_bins(
                (opened,), settled)
            cases += 1
    return cases


if __name__ == "__main__":
    print("PASS", verify(), "packed-message atom cases")
