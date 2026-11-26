"""Independent finite tests of the Boolean factor versus six signed regimes."""
from itertools import product
import unittest


def native_sieve(first,forced,previous_cones,previous_frees,direct,chosen):
    forced_previous = any(a and b for a,b in zip(forced,previous_cones))
    singleton = sum(forced)==1
    only_root = direct and not any(forced) and not any(chosen)
    no_previous = not any(a and b for a,b in zip(chosen,previous_frees))
    total = int(first and only_root)
    for bit in (False,True):
        total += int(not first and direct==bit)
        total -= int(not first and not forced_previous and direct==bit and no_previous)
    total -= int(not first and forced_previous and singleton and not direct and not any(chosen))
    return total


def factored(first,forced,previous_cones,previous_frees,direct,chosen):
    if first:
        return int(direct and not any(forced) and not any(chosen))
    no_previous = not any(a and b for a,b in zip(forced,previous_cones)) and \
        not any(a and b for a,b in zip(chosen,previous_frees))
    only_cone = sum(forced)==1 and not direct and not any(chosen)
    return (1-int(no_previous))*(1-int(only_cone))


class FactoredLayerTests(unittest.TestCase):
    def test_all_profiles_and_columns_through_three_each(self):
        for cones,frees in product(range(4),repeat=2):
            for bits in product((False,True),repeat=2*cones+2*frees+2):
                first,direct = bits[:2]
                forced = bits[2:2+cones]
                previous_cones = bits[2+cones:2+2*cones]
                previous_frees = bits[2+2*cones:2+2*cones+frees]
                chosen = bits[2+2*cones+frees:]
                self.assertEqual(native_sieve(first,forced,previous_cones,previous_frees,direct,chosen),
                    factored(first,forced,previous_cones,previous_frees,direct,chosen),bits)

    def test_weighted_row_column_reindexing(self):
        for vertices,frees in product(range(4),range(3)):
            columns_total = rows_total = 0
            profiles = [(i==0,(i%2==0,),(True,),tuple((f+i)%2==0 for f in range(frees)))
                for i in range(vertices)]
            for matrix in product((False,True),repeat=vertices*frees+vertices):
                direct = matrix[:vertices]
                rows = [matrix[vertices+f*vertices:vertices+(f+1)*vertices] for f in range(frees)]
                columns = [tuple(rows[f][v] for f in range(frees)) for v in range(vertices)]
                original = replacement = 1
                for v,(first,forced,previous_cones,previous_frees) in enumerate(profiles):
                    original *= native_sieve(first,forced,previous_cones,previous_frees,direct[v],columns[v])
                    replacement *= factored(first,forced,previous_cones,previous_frees,direct[v],columns[v])
                weight = 1+sum((f+1)*(v+2)*int(rows[f][v]) for f in range(frees) for v in range(vertices))
                columns_total += original*weight
                rows_total += replacement*weight
            self.assertEqual(columns_total,rows_total,(vertices,frees))


if __name__ == '__main__':
    unittest.main()
