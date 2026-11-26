"""Small independent sign/determinant and allowed-tree boundary checks."""
from itertools import permutations,product
from math import gcd
import unittest


def native_word_sign(columns,word):
    remaining = list(columns)
    result = 1
    for value in word:
        position = remaining.index(value)
        result *= (-1)**position
        remaining.pop(position)
    return result


def inversion_sign(permutation):
    return (-1)**sum(permutation[i]>permutation[j]
        for i in range(len(permutation)) for j in range(i+1,len(permutation)))


def cofactor_det(matrix):
    n = len(matrix)
    if not n:return 1
    return sum((-1)**column*matrix[0][column]*cofactor_det(
        [[matrix[row][j] for j in range(n) if j!=column] for row in range(1,n)])
        for column in range(n))


def leibniz_det(matrix):
    def term(permutation):
        result = inversion_sign(permutation)
        for row,column in enumerate(permutation):result *= matrix[row][column]
        return result
    return sum(term(p) for p in permutations(range(len(matrix))))


def gamma_weight(parent,child_period):
    period,payload = parent
    if child_period%period:return 0
    return period*(2**sum(gcd(d,child_period//period) for d in payload)-1)


class StandardDeterminantTests(unittest.TestCase):
    def test_native_sign_in_any_vertex_order(self):
        for n in range(8):
            columns = tuple(5+2*i for i in reversed(range(n)))
            for p in permutations(range(n)):
                self.assertEqual(native_word_sign(columns,[columns[i] for i in p]),inversion_sign(p))

    def test_all_small_integer_matrices(self):
        for n in range(4):
            for entries in product((-1,0,1),repeat=n*n):
                matrix = [entries[row*n:(row+1)*n] for row in range(n)]
                self.assertEqual(cofactor_det(matrix),leibniz_det(matrix))
                transpose = [[matrix[j][i] for j in range(n)] for i in range(n)]
                self.assertEqual(leibniz_det(matrix),leibniz_det(transpose))

    def test_gamma_minors_and_all_allowed_parent_sets(self):
        for n in range(3):
            for periods in product((1,2,3),repeat=n+1):
                nodes = [(period,(1,)) for period in periods]
                for enabled in product((False,True),repeat=n+1):
                    parents = [i for i in range(n+1) if enabled[i]]
                    matrix = [[sum(0 if parent==row+1 else
                        (gamma_weight(nodes[parent],periods[row+1]) if column==row else 0)-
                        (gamma_weight(nodes[parent],periods[row+1]) if column+1==parent else 0)
                        for parent in parents) for column in range(n)] for row in range(n)]
                    trees = 0
                    for tail in product(parents,repeat=n):
                        predecessor = (0,)+tail
                        rooted = True
                        for vertex in range(1,n+1):
                            seen = set()
                            while vertex and vertex not in seen:
                                seen.add(vertex)
                                vertex = predecessor[vertex]
                            rooted &= vertex==0
                        if rooted:
                            weight = 1
                            for vertex in range(1,n+1):
                                weight *= gamma_weight(nodes[predecessor[vertex]],periods[vertex])
                            trees += weight
                    self.assertEqual(leibniz_det(matrix),trees,(nodes,parents))


if __name__=='__main__':
    unittest.main()
