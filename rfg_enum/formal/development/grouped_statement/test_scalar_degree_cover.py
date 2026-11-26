"""Independent exhaustive tiny-matrix check of the scalar coverage formula."""
from collections import Counter
from itertools import product
from math import comb
import unittest


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def kernel(free,mandatory,columns):
    total = 0
    for kept in range(mandatory+1):
        term = choose(mandatory,kept)*(-1)**(mandatory-kept)
        for degree,required in columns:
            term *= 0 if required and degree == 0 else choose(free+kept,degree)
        total += term
    return total


class ScalarCoverTests(unittest.TestCase):
    def test_all_small_source_degree_fibers(self):
        for rows,free,mandatory in product(range(4),range(3),range(3)):
            slots = free+mandatory
            counts = Counter()
            for bits in product((0,1),repeat=rows*slots):
                degrees = tuple(sum(bits[r*slots:(r+1)*slots]) for r in range(rows))
                if all(degrees) and all(any(bits[r*slots+t] for r in range(rows)) for t in range(free,slots)):
                    counts[degrees] += 1
            for degrees in product(range(slots+2),repeat=rows):
                self.assertEqual(kernel(free,mandatory,[(d,True) for d in degrees]),counts[degrees],
                    (rows,free,mandatory,degrees))

    def test_all_small_exit_degree_fibers(self):
        for sources,slots in product(range(4),range(4)):
            for required in product((False,True),repeat=sources):
                counts = Counter()
                for bits in product((0,1),repeat=sources*slots):
                    degrees = tuple(sum(bits[s*slots:(s+1)*slots]) for s in range(sources))
                    if all(not required[s] or degrees[s]>0 for s in range(sources)) and \
                            all(any(bits[s*slots+t] for s in range(sources)) for t in range(slots)):
                        counts[degrees] += 1
                for degrees in product(range(slots+2),repeat=sources):
                    self.assertEqual(kernel(0,slots,list(zip(degrees,required))),counts[degrees],
                        (sources,slots,required,degrees))


if __name__ == '__main__':
    unittest.main()
