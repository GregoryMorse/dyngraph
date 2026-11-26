"""Boolean-function sequence utilities and an OEIS DAG triangle generator.

Target sequences from Harrison/Sloane notes:
- A000654, A000133, A000612, A000370, A000613, A000614, A001320, A000610.

Also included because it is structurally central:
- A000585.

Status in this file:
- Implemented with formulas/partition-combinatorial code: A000133, A001320,
  A000612, A000616, A000610, A000370.
- Implemented with group-theoretic cycle indices (no brute-force group
  enumeration): A000585, A000613 (GL(n,2)); A000214, A053037, A000614
  (AG(n,2)); A000654
  (two-sided action of the hyperoctahedral group C_2 wr S_n on the hypercube).

Notes:
- A000616 is included because it is used directly by A000370 and A000610.
- A000613 is derived as A000585 / 2.
- verify() checks every term of each sequence's OEIS DATA section: A000133 and
  A000585/A000613/A000214/A000614 through n=8, A053037 through n=10,
  A000612/A000370 through n=8, A000616
  through n=8, A000610 and A001320 through n=9, and A000654 through n=6.  All
  sequences are computed by closed form or cycle index, so the ranges are DATA
  limits, not algorithmic ones.
- Run with --oeis dag-one-source-one-sink for the arc-count triangle whose
  row sums give A165950. This mode needs only the Python standard library.
"""

from __future__ import annotations

import math
from fractions import Fraction
from functools import reduce
from operator import mul


def _prime_factorization(n: int) -> dict[int, int]:
  """Return prime factorization of n as {prime: exponent}."""
  if n < 1:
    raise ValueError("n must be >= 1")
  fac: dict[int, int] = {}
  d = 2
  m = n
  while d * d <= m:
    while m % d == 0:
      fac[d] = fac.get(d, 0) + 1
      m //= d
    d += 1 if d == 2 else 2
  if m > 1:
    fac[m] = fac.get(m, 0) + 1
  return fac


def _mobius(n: int) -> int:
  """Mobius function mu(n)."""
  if n == 1:
    return 1
  fac = _prime_factorization(n)
  if any(e > 1 for e in fac.values()):
    return 0
  return -1 if (len(fac) % 2) else 1


def _divisors(n: int) -> list[int]:
  """All positive divisors of n, sorted."""
  small: list[int] = []
  large: list[int] = []
  d = 1
  while d * d <= n:
    if n % d == 0:
      small.append(d)
      if d * d != n:
        large.append(n // d)
    d += 1
  return small + list(reversed(large))


def _partition_lin(n: int, d: int, depth: int = 0):
  """OEIS-style linear partition helper used by A000616/A000610 code."""
  if d == depth:
    if n == 0:
      yield ()
    return
  for i in range(n + 1):
    rem = n - i * (depth + 1)
    if rem < 0:
      break
    for item in _partition_lin(rem, d, depth=depth + 1):
      yield item + (i,)


def _partitions_nondec(n: int, min_part: int = 1):
  """Yield nondecreasing integer partitions of n as tuples."""
  if n == 0:
    yield ()
    return
  yield (n,)
  for i in range(min_part, n // 2 + 1):
    for p in _partitions_nondec(n - i, i):
      yield (i,) + p


def _num_equiv_bool_func_np(n: int, self_complementary: bool = False) -> int:
  """Core routine from OEIS A000370 program block.

  self_complementary=False gives A000616(n) for n >= 0.
  self_complementary=True gives A000610(n) for n >= 0.
  """

  def e(k: int) -> int:
    return sum((1 << d) * _mobius(k // d) for d in _divisors(k)) // k

  def g(two_k: int) -> int:
    return sum(
      (1 << (d // 2)) * _mobius(two_k // d)
      for d in _divisors(two_k)
      if (two_k // 2) % d != 0
    ) // two_k

  total = 0
  denom = math.factorial(n) * (1 << n)
  for j in _partition_lin(n, n):
    # Weight from cycle counts in S_n wr C_2 action.
    coeff_den = reduce(
      mul,
      (math.factorial(ji) * (2 * (n - i)) ** ji for i, ji in enumerate(j)),
      1,
    )
    outer = math.factorial(n) * (1 << n) // coeff_den

    if n == 0:
      products = [[(1, 1)]]
    else:
      products = None
      for i in range(1, n + 1):
        ji = j[n - i]
        for _ in range(ji):
          block = [
            [(d, e(d)) for d in _divisors(i)],
            [(d, g(d)) for d in _divisors(2 * i) if i % d != 0],
          ]
          if products is None:
            products = block
          else:
            next_products = []
            for a in products:
              for b in block:
                next_products.append(
                  [
                    (math.lcm(p, q), math.gcd(p, q) * ip * jq)
                    for p, ip in a
                    for q, jq in b
                  ]
                )
            products = next_products

    inner = 0
    for a in products:
      term = 1
      for d, x in a:
        if self_complementary and (d & 1):
          term = 0
          break
        term *= 1 << x
      inner += term

    total += outer * inner

  return total // denom


def a000616(n: int) -> int:
  """A000616 with true OEIS offset behavior.

  OEIS offset is -1 and a(-1) = 1 by convention.
  """
  if n == -1:
    return 1
  if n < -1:
    raise ValueError("A000616 is defined for n >= -1")
  return _num_equiv_bool_func_np(n, self_complementary=False)


def a000610(n: int) -> int:
  """A000610: number of self-complementary Boolean functions of n variables."""
  if n < 0:
    raise ValueError("A000610 is defined for n >= 0")
  return _num_equiv_bool_func_np(n, self_complementary=True)


def a000370(n: int) -> int:
  """A000370: NPN-equivalence classes of Boolean functions of n or fewer vars."""
  if n < 0:
    raise ValueError("A000370 is defined for n >= 0")
  return (a000616(n) + a000610(n)) // 2


def a000612(n: int) -> int:
  """A000612: P-equivalence classes of switching functions of n or fewer vars / 2."""
  if n < 0:
    raise ValueError("A000612 is defined for n >= 0")

  fracs: list[tuple[int, int]] = []
  for l in _partitions_nondec(n):
    w = math.lcm(*l) if l else 1
    num_exp = sum(reduce(mul, ((1 << math.gcd(t, li)) for li in l), 1) for t in range(1, w + 1)) // w
    x = 1 << num_exp

    max_j = max(l, default=0)
    y = 1
    for j in range(1, max_j + 1):
      c = sum(1 for li in l if li == j)
      y *= (j ** c) * math.factorial(c)
    fracs.append((x, y))

  m = math.lcm(*(z for _, z in fracs)) if fracs else 1
  return (sum(x * (m // y) for x, y in fracs) // m) // 2


def a001320(n: int) -> int:
  """A001320: self-complementary Boolean functions up to variable complementation."""
  if n < 1:
    raise ValueError("A001320 is defined for n >= 1")
  # a(n) = 2^(2^(n-1)) * (2^n - 1) / 2^n.
  return ((1 << (1 << (n - 1))) * ((1 << n) - 1)) >> n


def a000133(n: int) -> int:
  """A000133: number of Boolean functions of n variables."""
  if n < 1:
    raise ValueError("A000133 is defined for n >= 1")
  # a(n) = (2^(2^n) + (2^n-1)*2^(2^(n-1)+1)) / 2^(n+1)
  return ((1 << (1 << n)) + (((1 << n) - 1) << (1 + (1 << (n - 1))))) >> (n + 1)


def _centralizer_size_from_cycle_type(cycle_type: tuple[tuple[int, int], ...]) -> int:
  """Centralizer size in S_N from cycle type."""
  z = 1
  for l, m in cycle_type:
    z *= (l ** m) * math.factorial(m)
  return z


# Compact cycle-index core (sufficient for GL/AG over GF(2)).
# A monomial is dict[int cycle_len, int exponent].
# A cycle index is dict[key -> Fraction], where key is sorted (len, exp) pairs.


def _mono_key(m: dict[int, int]) -> tuple[tuple[int, int], ...]:
  return tuple(sorted((k, v) for k, v in m.items() if v != 0))


def _key_to_mono(k: tuple[tuple[int, int], ...]) -> dict[int, int]:
  return {i: e for i, e in k}


def _ci_zero() -> dict[tuple[tuple[int, int], ...], Fraction]:
  return {}


def _ci_one() -> dict[tuple[tuple[int, int], ...], Fraction]:
  return {(): Fraction(1, 1)}


def _ci_from_mono(m: dict[int, int], coeff: Fraction = Fraction(1, 1)) -> dict[tuple[tuple[int, int], ...], Fraction]:
  return {_mono_key(m): coeff}


def _ci_add(dst: dict[tuple[tuple[int, int], ...], Fraction], src: dict[tuple[tuple[int, int], ...], Fraction]) -> dict[tuple[tuple[int, int], ...], Fraction]:
  out = dict(dst)
  for k, c in src.items():
    out[k] = out.get(k, Fraction(0, 1)) + c
    if out[k] == 0:
      del out[k]
  return out


def _mono_harary(a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
  # Harary product on cycle monomials: lcm/gcd interaction of cycle structures.
  if not a:
    return dict(b)
  if not b:
    return dict(a)
  out: dict[int, int] = {}
  for i, ai in a.items():
    for j, bj in b.items():
      l = math.lcm(i, j)
      out[l] = out.get(l, 0) + math.gcd(i, j) * ai * bj
  return out


def _ci_harary_mul(a: dict[tuple[tuple[int, int], ...], Fraction], b: dict[tuple[tuple[int, int], ...], Fraction]) -> dict[tuple[tuple[int, int], ...], Fraction]:
  out = _ci_zero()
  for ka, ca in a.items():
    ma = _key_to_mono(ka)
    for kb, cb in b.items():
      mb = _key_to_mono(kb)
      k = _mono_key(_mono_harary(ma, mb))
      out[k] = out.get(k, Fraction(0, 1)) + ca * cb
      if out[k] == 0:
        del out[k]
  return out


def _ci_harary_pow(ci: dict[tuple[tuple[int, int], ...], Fraction], n: int) -> dict[tuple[tuple[int, int], ...], Fraction]:
  if n < 0:
    raise ValueError("negative power")
  if n == 0:
    return _ci_one()
  if n == 1:
    return dict(ci)
  r = _ci_one()
  b = dict(ci)
  e = n
  while e > 0:
    if e & 1:
      r = _ci_harary_mul(r, b)
    e >>= 1
    if e:
      b = _ci_harary_mul(b, b)
  return r


def _ci_scale(ci: dict[tuple[tuple[int, int], ...], Fraction], s: Fraction) -> dict[tuple[tuple[int, int], ...], Fraction]:
  if s == 0:
    return _ci_zero()
  return {k: c * s for k, c in ci.items()}


def _ci_apply_binary_colors(ci: dict[tuple[tuple[int, int], ...], Fraction]) -> int:
  # Z_G(2,2,...) = sum coeff * 2^(sum exponents)
  v = Fraction(0, 1)
  for k, c in ci.items():
    cycles = sum(e for _, e in k)
    v += c * (1 << cycles)
  if v.denominator != 1:
    raise ValueError("non-integer cycle-index evaluation")
  return v.numerator


def _ci_apply_01(ci: dict[tuple[tuple[int, int], ...], Fraction]) -> int:
  # apply(0,1): odd cycle variables mapped to 0, even to 2.
  v = Fraction(0, 1)
  for k, c in ci.items():
    ok = True
    power = 0
    for l, e in k:
      if (l & 1) == 1 and e > 0:
        ok = False
        break
      if (l & 1) == 0:
        power += e
    if ok:
      v += c * (1 << power)
  if v.denominator != 1:
    raise ValueError("non-integer cycle-index evaluation")
  return v.numerator


def _partitions_exact(n: int, max_part: int | None = None):
  """Yield integer partitions of n in nonincreasing form."""
  if n == 0:
    yield ()
    return
  if max_part is None:
    max_part = n
  for p in range(min(max_part, n), 1 - 1, -1):
    for rest in _partitions_exact(n - p, p):
      yield (p,) + rest


def _count_form(parts: tuple[int, ...], n: int) -> list[int]:
  c = [0] * (n + 1)
  for p in parts:
    c[p] += 1
  return c


def _compositions_nonneg(total: int, k: int):
  if k == 0:
    if total == 0:
      yield ()
    return
  if k == 1:
    yield (total,)
    return
  for x in range(total + 1):
    for tail in _compositions_nonneg(total - x, k - 1):
      yield (x,) + tail


def _phi(n: int) -> int:
  if n <= 0:
    raise ValueError("phi defined for positive integers")
  fac = _prime_factorization(n)
  out = n
  for p in fac:
    out = out // p * (p - 1)
  return out


def _get_exponents_gl(k: int, q: int = 2) -> tuple[list[list[int]], list[list[int]]]:
  # Port of getExponents from jOEIS GeneralLinearCycleIndex.
  a: list[list[int]] = []
  b: list[list[int]] = []
  seen: set[int] = set()
  for i in range(k):
    dd = i + 1
    aa: list[int] = []
    bb: list[int] = []
    c = q ** dd - 1
    for z in _divisors(c):
      if dd == 1 and z == 1:
        aa.append(z)
        bb.append(1)
        seen.add(z)
      else:
        f = _phi(z)
        if f % dd == 0 and z not in seen:
          aa.append(z)
          bb.append(f // dd)
          seen.add(z)
    a.append(aa)
    b.append(bb)
  return a, b


def _kung(d: int, lam_count: list[int], q: int = 2) -> int:
  mu = 0
  ans = 1
  for i in range(1, len(lam_count)):
    for j in range(i, len(lam_count)):
      mu += lam_count[j]
    qp = q ** (d * mu)
    for j in range(1, lam_count[i] + 1):
      ans *= (qp - (q ** ((mu - j) * d)))
  return ans


def _hypercompanion_cycle_type(d: int, exp: int, i: int, p: int = 2, q: int = 2) -> dict[int, int]:
  e = [0] * i
  e[0] = exp
  k = 1
  for j in range(1, i):
    e[j] = e[j - 1]
    if k < j + 1:
      k *= p
      e[j] *= p
  mm: dict[int, int] = {1: 1}
  t = q ** d
  t1 = t - 1
  mm[exp] = mm.get(exp, 0) + (t1 // exp)
  for j in range(1, i):
    t1 *= t
    mm[e[j]] = mm.get(e[j], 0) + (t1 // e[j])
  return mm


def _hypercompanion_cycle_type_aff(i: int, p: int = 2, q: int = 2) -> tuple[dict[int, int], Fraction]:
  e = 1
  while i > e:
    e *= p
  mono = {e: (q ** (i - 1)) // e}
  coeff = Fraction((q ** (i - 2)) * (q - 1), 1)
  return mono, coeff


def _multinomial_ext(a: int, count_form: list[int]) -> int:
  den = 1
  s = a
  for j in count_form:
    s -= j
    den *= math.factorial(j)
  den *= math.factorial(s)
  return math.factorial(a) // den


def _gl_cycle_type_poly_part(d: int, exp: int, mu: list[int], p: int = 2, q: int = 2) -> dict[tuple[tuple[int, int], ...], Fraction]:
  res = _ci_one()
  for i in range(1, len(mu)):
    if mu[i] != 0:
      hct = _hypercompanion_cycle_type(d, exp, i, p, q)
      res = _ci_harary_mul(res, _ci_harary_pow(_ci_from_mono(hct), mu[i]))
  return _ci_scale(res, Fraction(1, _kung(d, mu, q)))


def _ag_cycle_type_poly_part(d: int, exp: int, mu: list[int], p: int = 2, q: int = 2) -> dict[tuple[tuple[int, int], ...], Fraction]:
  res = _ci_one()
  if d != 1 or (q != 2 and exp != 1):
    for i in range(1, len(mu)):
      if mu[i] != 0:
        hct = _hypercompanion_cycle_type(d, exp, i, p, q)
        t = _ci_from_mono(hct, Fraction(q ** (d * i), 1))
        res = _ci_harary_mul(res, _ci_harary_pow(t, mu[i]))
  else:
    for i in range(1, len(mu)):
      if mu[i] != 0:
        hct = _hypercompanion_cycle_type(d, exp, i, p, q)
        t = _ci_from_mono(hct, Fraction(q ** (i - 1), 1))
        aff_mono, aff_coeff = _hypercompanion_cycle_type_aff(i + 1, p, q)
        t = _ci_add(t, _ci_from_mono(aff_mono, aff_coeff))
        res = _ci_harary_mul(res, _ci_harary_pow(t, mu[i]))
  return _ci_scale(res, Fraction(1, _kung(d, mu, q)))


def _general_linear_cycle_index(k: int, affine: bool = False, q: int = 2, p: int = 2) -> dict[tuple[tuple[int, int], ...], Fraction]:
  v1, v2 = _get_exponents_gl(k, q)
  res = _ci_zero()
  for part in _partitions_exact(k):
    c = _count_form(part, k)
    zs1 = _ci_from_mono({1: 1})
    for i in range(1, len(c)):
      if c[i] <= 0:
        continue
      zs2 = _ci_zero()
      choices = len(v1[i - 1])
      for c1 in _compositions_nonneg(c[i], choices):
        zs3 = _ci_one()
        for j, c1j in enumerate(c1):
          if c1j == 0:
            continue
          zs4 = _ci_zero()
          pc2k = v2[i - 1][j]
          for p2 in _partitions_exact(c1j):
            if len(p2) > pc2k:
              continue
            c2 = _count_form(p2, c1j)
            zs5 = _ci_one()
            for l in p2:
              if l == 0:
                continue
              zs6 = _ci_zero()
              for p3 in _partitions_exact(l):
                c3 = _count_form(p3, l)
                term = _ag_cycle_type_poly_part(i, v1[i - 1][j], c3, p, q) if affine else _gl_cycle_type_poly_part(i, v1[i - 1][j], c3, p, q)
                zs6 = _ci_add(zs6, term)
              zs5 = _ci_harary_mul(zs5, zs6)
            zs5 = _ci_scale(zs5, Fraction(_multinomial_ext(pc2k, c2), 1))
            zs4 = _ci_add(zs4, zs5)
          zs3 = _ci_harary_mul(zs3, zs4)
        zs2 = _ci_add(zs2, zs3)
      zs1 = _ci_harary_mul(zs1, zs2)
    res = _ci_add(res, zs1)
  if affine:
    res = _ci_scale(res, Fraction(1, q ** k))
  return res


_A000585_OEIS = [
  4,
  8,
  20,
  92,
  2744,
  950998216,
  2076795963681989019155896,
  21651217007530946175606768762255421159692845640522169779616,
]

_A000613_OEIS = [
  2,
  4,
  10,
  46,
  1372,
  475499108,
  1038397981840994509577948,
  10825608503765473087803384381127710579846422820261084889808,
]

_A000214_OEIS = [
  3,
  5,
  10,
  32,
  382,
  15768919,
  16224999167506438730294,
  84575066435667906978109556031081616704183639810103015118,
]

_A053037_OEIS = [
  1,
  1,
  2,
  4,
  30,
  7679,
  271272025838,
  15720888748969530981971252414,
  14069509983003731045582973059193483755803287927789561328867085226,
  1263863542103738914337052461143370675118811161046459223145205641421535664947642082708619717652803582292264797662579828105738049380777191460,
]

_A000614_OEIS = [
  2,
  3,
  6,
  18,
  206,
  7888299,
  8112499583888855378066,
  42287533217833953489054778023401252726576585396037133766,
]

_A000654_OEIS = [
  1,
  2,
  52,
  142090700,
  17844701940501123640681816160,
  59757436204078657410908164193971330396709572693816353610758085074676243846093824,
]


def a000613(n: int) -> int:
  """A000613: number of Boolean-function classes for n variables.

  Formula from OEIS: a(n) = A000585(n) / 2.

  Implementation policy:
  - delegates to A000585, then divides by 2.
  """
  if n < 1:
    raise ValueError("A000613 is defined for n >= 1")
  return a000585(n) // 2


def a000585(n: int) -> int:
  """A000585: number of equivalence classes under GL(n,2).

  Cycle-index of GL(n,2) (Fripertinger/Kung construction) evaluated with two
  colors; valid for all n >= 1 with no brute-force special cases.
  """
  if n < 1:
    raise ValueError("A000585 is defined for n >= 1")
  ci = _general_linear_cycle_index(n, affine=False, q=2, p=2)
  return _ci_apply_binary_colors(ci)


def a000214(n: int) -> int:
  """A000214: Boolean-function classes under invertible affine input changes."""
  if n < 1:
    raise ValueError("A000214 is defined for n >= 1")
  return _ci_apply_binary_colors(_general_linear_cycle_index(n, affine=True))


def a053037(n: int) -> int:
  """A053037: affine-input classes fixed by output complementation."""
  if n < 1:
    raise ValueError("A053037 is defined for n >= 1")
  return _ci_apply_01(_general_linear_cycle_index(n, affine=True))


def a000614(n: int) -> int:
  """A000614: complemented types of Boolean functions under AG(n,2).

  Cycle-index of the affine group AG(n,2) evaluated with the plain (two-color)
  and self-complementary substitutions; valid for all n >= 1.
  """
  if n < 1:
    raise ValueError("A000614 is defined for n >= 1")
  ci = _general_linear_cycle_index(n, affine=True, q=2, p=2)
  return (_ci_apply_binary_colors(ci) + _ci_apply_01(ci)) // 2


def _hyperoctahedral_hypercube_distribution(
  n: int,
) -> dict[tuple[tuple[int, int], ...], int]:
  """Cycle-type distribution of the hyperoctahedral group on the hypercube.

  The group H = C_2 wr S_n (variable permutations and complementations,
  |H| = 2^n * n!) acts on the 2^n Boolean input vectors as the automorphism
  group of the n-cube.  Returns a map from the cycle type of the induced
  permutation of GF(2)^n (as sorted (length, multiplicity) pairs) to the number
  of group elements realizing it.

  Enumeration is over conjugacy classes of H, indexed by splitting each cycle
  length of the underlying S_n permutation into positive and negative signed
  cycles.  A positive k-cycle contributes e(d) cycles of each length d | k
  (binary-necklace counts); a negative k-cycle contributes g(d) cycles for the
  even divisors d | 2k that do not divide k.  The hypercube factorises over the
  coordinate cycles, so per-cycle contributions combine by the Harary (lcm/gcd)
  product.  The signed cycle type (a_k positive, b_k negative k-cycles) has
  centralizer prod_k (2k)^(a_k+b_k) a_k! b_k! in H, giving its class size.
  """

  def e(k: int) -> int:
    return sum((1 << d) * _mobius(k // d) for d in _divisors(k)) // k

  def g(two_k: int) -> int:
    return sum(
      (1 << (d // 2)) * _mobius(two_k // d)
      for d in _divisors(two_k)
      if (two_k // 2) % d != 0
    ) // two_k

  def _mono_harary_pow(m: dict[int, int], k: int) -> dict[int, int]:
    r: dict[int, int] = {}
    for _ in range(k):
      r = _mono_harary(r, m)
    return r

  h_size = math.factorial(n) * (1 << n)
  dist: dict[tuple[tuple[int, int], ...], int] = {}
  for part in _partitions_exact(n):
    counts: dict[int, int] = {}
    for p in part:
      counts[p] = counts.get(p, 0) + 1
    # (hypercube monomial, centralizer order) over sign splits of each length.
    combos: list[tuple[dict[int, int], int]] = [({}, 1)]
    for k in sorted(counts):
      m = counts[k]
      pos = {d: e(d) for d in _divisors(k)}
      neg = {d: g(d) for d in _divisors(2 * k) if k % d != 0}
      local: list[tuple[dict[int, int], int]] = []
      for a in range(m + 1):
        b = m - a
        mono = _mono_harary(_mono_harary_pow(pos, a), _mono_harary_pow(neg, b))
        cent = (2 * k) ** (a + b) * math.factorial(a) * math.factorial(b)
        local.append((mono, cent))
      combos = [
        (_mono_harary(mo, mo2), ce * ce2)
        for mo, ce in combos
        for mo2, ce2 in local
      ]
    for mono, cent in combos:
      key = _mono_key(mono)
      dist[key] = dist.get(key, 0) + h_size // cent
  if sum(dist.values()) != h_size:  # class sizes must exhaust the group
    raise ValueError("hyperoctahedral class sizes do not sum to |H|")
  return dist


def a000654(n: int) -> int:
  """A000654: invertible Boolean functions of n variables.

  Two invertible functions (bijections of GF(2)^n) are equivalent under
  independent permutation/complementation of the input and output variables,
  i.e. under the two-sided action of H x H with H = C_2 wr S_n.  Burnside over
  H x H gives sum_tau a(tau)^2 * z_tau / |H|^2, where a(tau) is the number of
  elements of H with hypercube cycle type tau and z_tau is the S_(2^n)
  centralizer size of that type.  Using the exact cycle-type distribution of H
  (see :func:`_hyperoctahedral_hypercube_distribution`) this is group-theoretic
  and valid for all n >= 1.
  """
  if n < 1:
    raise ValueError("A000654 is defined for n >= 1")
  dist = _hyperoctahedral_hypercube_distribution(n)
  h_size = math.factorial(n) * (1 << n)
  total = sum(
    a_tau * a_tau * _centralizer_size_from_cycle_type(key)
    for key, a_tau in dist.items()
  )
  return total // (h_size * h_size)


# ---------------------------------------------------------------------------
# Sibling sequences in the Harrison classification that the machinery above
# yields directly (each completes a cell of the "which subgroup acts" table).
# ---------------------------------------------------------------------------


def a003180(n: int) -> int:
  """A003180: Boolean functions under the symmetric group S_n alone.

  Permutation of variables without complementation; a(n) = 2 * A000612(n).
  """
  if n < 0:
    raise ValueError("A003180 is defined for n >= 0")
  return 2 * a000612(n)


def a000231(n: int) -> int:
  """A000231: Boolean functions under the complementing group (C_2)^n alone.

  Burnside over the 2^n input translations (a nonzero shift pairs the 2^n
  points into 2^(n-1) transpositions):
  a(n) = (2^(2^n) + (2^n - 1) * 2^(2^(n-1))) / 2^n.
  """
  if n < 0:
    raise ValueError("A000231 is defined for n >= 0")
  if n == 0:
    return 2
  return (1 << ((1 << n) - n)) + ((1 << n) - 1) * (1 << ((1 << (n - 1)) - n))


def a000371(n: int) -> int:
  """A000371: Boolean functions of exactly n variables (no group).

  Inverse binomial transform of 2^(2^n): a(n) = Sum_k (-1)^(n-k) C(n,k) 2^(2^k).
  This is the "exactly n" counterpart of the raw count 2^(2^n).
  """
  if n < 0:
    raise ValueError("A000371 is defined for n >= 0")
  return sum(
    (-1) ** (n - k) * math.comb(n, k) * (1 << (1 << k)) for k in range(n + 1)
  )


def a000618(n: int) -> int:
  """A000618: nondegenerate Boolean functions (NP classes of exactly n vars).

  a(0) = 2; for n > 0, a(n) = A000616(n) - A000616(n-1) (subtract the classes
  already realized with fewer variables).
  """
  if n < 0:
    raise ValueError("A000618 is defined for n >= 0")
  if n == 0:
    return 2
  return a000616(n) - a000616(n - 1)


def a317794(n: int) -> int:
  """A317794: non-isomorphic set-systems on n vertices with no singletons.

  Piesk's identity a(n) = A000616(n) - A000370(n); equivalently the NPN classes
  that are not self-complementary, halved: (A000616(n) - A000610(n)) / 2.
  """
  if n < 0:
    raise ValueError("A317794 is defined for n >= 0")
  return a000616(n) - a000370(n)


def verify() -> None:
  """Assertion suite covering the full DATA range of each OEIS sequence."""
  # A000370: NPN classes, offset 0, DATA n=0..8.
  assert [a000370(n) for n in range(0, 9)] == [
    1,
    2,
    4,
    14,
    222,
    616126,
    200253952527184,
    263735716028826576482466871188128,
    5609038300883759793482640992086670939164957990135057216103303119630336,
  ]

  # A000610: self-complementary functions, offset 0, DATA n=0..9.
  assert [a000610(n) for n in range(0, 10)] == [
    0,
    1,
    2,
    6,
    42,
    4094,
    98210640,
    148947659711650464,
    872404773126414633407736134582136832,
    88627167739308536281147085615274891669779458770791192509009429292662497280,
  ]

  # A000616: irreducible functions, offset -1, DATA n=-1..8.
  assert [a000616(n) for n in range(-1, 9)] == [
    1,
    2,
    3,
    6,
    22,
    402,
    1228158,
    400507806843728,
    527471432057653004017274030725792,
    11218076601767519586965281984173341005925142853855481024470471657123840,
  ]

  # A000612: P-equivalence classes / 2, offset 0, DATA n=0..8.
  assert [a000612(n) for n in range(0, 9)] == [
    1,
    2,
    6,
    40,
    1992,
    18666624,
    12813206169137152,
    33758171486592987164087845043830784,
    1435913805026242504952006868879460423834904914948818373264705576411070464,
  ]

  # A000133: Boolean functions, offset 1, DATA n=1..8.
  assert [a000133(n) for n in range(1, 9)] == [
    2,
    5,
    30,
    2288,
    67172352,
    144115192303714304,
    1329227995784915891206435945914040320,
    226156424291633194186662080095093570364871077725232774230036394136943198208,
  ]

  # A001320: self-complementary up to complementations, offset 1, DATA n=1..9.
  assert [a001320(n) for n in range(1, 10)] == [
    1,
    3,
    14,
    240,
    63488,
    4227858432,
    18302628885633695744,
    338953138925153547590470800371487866880,
    115565932813024562229384322928592814283244066726840484812818018414147674308608,
  ]

  # Cycle-index sequences, compared against full OEIS DATA lists.
  assert [a000585(n) for n in range(1, 9)] == _A000585_OEIS[0:8]
  assert [a000613(n) for n in range(1, 9)] == _A000613_OEIS[0:8]
  assert [a000214(n) for n in range(1, 9)] == _A000214_OEIS
  assert [a053037(n) for n in range(1, 11)] == _A053037_OEIS
  assert [a000614(n) for n in range(1, 9)] == _A000614_OEIS[0:8]
  assert all(a000214(n) + a053037(n) == 2 * a000614(n) for n in range(1, 11))
  assert [a000654(n) for n in range(1, 7)] == _A000654_OEIS[0:6]

  # Sibling Harrison-family sequences (full DATA range).
  assert [a003180(n) for n in range(0, 9)] == [
    2,
    4,
    12,
    80,
    3984,
    37333248,
    25626412338274304,
    67516342973185974328175690087661568,
    2871827610052485009904013737758920847669809829897636746529411152822140928,
  ]

  assert [a000231(n) for n in range(0, 9)] == [
    2,
    3,
    7,
    46,
    4336,
    134281216,
    288230380379570176,
    2658455991569831764110243006194384896,
    452312848583266388373324160190187140390789016525312000869601987902398529536,
  ]

  assert [a000371(n) for n in range(0, 9)] == [
    2,
    2,
    10,
    218,
    64594,
    4294642034,
    18446744047940725978,
    340282366920938463334247399005993378250,
    115792089237316195423570985008687907850547725730273056332267095982282337798562,
  ]

  assert [a000618(n) for n in range(0, 9)] == [
    2,
    1,
    3,
    16,
    380,
    1227756,
    400507805615570,
    527471432057653003616766223882064,
    11218076601767519586965281984173341005397671421797828020453197626398048,
  ]

  assert [a317794(n) for n in range(0, 9)] == [
    1,
    1,
    2,
    8,
    180,
    612032,
    200253854316544,
    263735716028826427534807159537664,
    5609038300883759793482640992086670066760184863720423808367168537493504,
  ]


# ===========================================================================
# OEIS submission proposals.
#
# Compact, cross-referenced programs/formulas suitable for the corresponding
# OEIS entries -- the readable code above is the reference; these are the terse
# "one program per idea, referenced from siblings" form OEIS prefers.  The
# distribution hub is A000370, whose published program already defines
# get_num_equiv_bool_func (and the necklace helpers e, g); A000612 publishes the
# partition-sum a(n).  Downstream entries reuse those rather than restating them.
#
# Every program string below is exercised verbatim against OEIS DATA by
# verify_proposals(); each is confirmed absent from the target entry as of the
# provenance snapshot in this file's git history.
# ===========================================================================

PROPOSALS: dict[str, dict[str, object]] = {
  "A000612": {
    "title": "P-equivalence classes of switching functions of n or fewer "
    "variables, divided by 2.",
    "gap": "Replaces the existing dense manual-LCM program with a much shorter "
    "sympy version (same a(n), so A003180 keeps referencing it).",
    "uses": "sympy.Rational and sympy.utilities.iterables.partitions",
    "formula": None,
    "program": (
      "(Python)\n"
      "from sympy import Rational\n"
      "from sympy.utilities.iterables import partitions\n"
      "from math import gcd, lcm, factorial, prod\n"
      "def a(n):\n"
      "    t = 0\n"
      "    for p in partitions(n):               # p = {part: multiplicity}: a cycle type of S_n\n"
      "        ks = [k for k, v in p.items() for _ in range(v)]\n"
      "        w = lcm(*ks)                       # order of the induced permutation of GF(2)^n\n"
      "        c = sum(2**sum(gcd(j, k) for k in ks) for j in range(1, w + 1)) // w   # its cycles\n"
      "        t += Rational(2**c, prod(k**v * factorial(v) for k, v in p.items()))  # / centralizer\n"
      "    return int(t) // 2                     # A000612 = A003180/2 = (S_n-orbits of 2^(2^n))/2\n"
      "[a(n) for n in range(13)]"
    ),
  },
  "A000133": {
    "title": "Number of Boolean functions of n variables.",
    "gap": "OEIS has the closed form (Irvine) but no program.",
    "uses": None,
    "formula": None,
    "program": (
      "(Python)\n"
      "def A000133(n): return (2**2**n + (2**n-1)*2**(2**(n-1)+1)) >> (n+1)\n"
      "[A000133(n) for n in range(1, 12)]"
    ),
  },
  "A001320": {
    "title": "Self-complementary Boolean functions up to complementations.",
    "gap": "OEIS has the closed form but no program.",
    "uses": None,
    "formula": None,
    "program": (
      "(Python)\n"
      "def A001320(n): return (2**2**(n-1)*(2**n-1)) >> n\n"
      "[A001320(n) for n in range(1, 12)]"
    ),
  },
  "A000231": {
    "title": "Boolean functions under the complementing group (C_2)^n.",
    "gap": "OEIS has a PARI program; no Python.",
    "uses": None,
    "formula": None,
    "program": (
      "(Python)\n"
      "def A000231(n): return 2 if n<1 else 2**(2**n-n) + (2**n-1)*2**(2**(n-1)-n)\n"
      "[A000231(n) for n in range(0, 11)]"
    ),
  },
  "A000371": {
    "title": "Boolean functions of exactly n variables (inverse binomial "
    "transform of 2^(2^n)).",
    "gap": "OEIS has PARI/Magma; no Python.",
    "uses": None,
    "formula": None,
    "program": (
      "(Python)\n"
      "from math import comb\n"
      "def A000371(n): return sum((-1)**(n-k)*comb(n,k)*2**2**k for k in range(n+1))\n"
      "[A000371(n) for n in range(0, 11)]"
    ),
  },
  "A003180": {
    "title": "Boolean functions under the symmetric group S_n.",
    "gap": "OEIS has the identity a(n)=2*A000612(n) but no program.",
    "uses": "a(n) from A000612",
    "formula": None,
    "program": (
      "(Python)\n"
      "# Using function a from A000612.\n"
      "def A003180(n): return 2*a(n)\n"
      "[A003180(n) for n in range(0, 11)]"
    ),
  },
  "A317794": {
    "title": "Non-isomorphic set-systems on n vertices with no singletons.",
    "gap": "OEIS has Piesk's identity a(n)=A000616(n)-A000370(n) but no program.",
    "uses": "get_num_equiv_bool_func from A000370",
    "formula": None,
    "program": (
      "(Python)\n"
      "# Using function get_num_equiv_bool_func from A000370.\n"
      "def A317794(n): return (get_num_equiv_bool_func(n) - "
      "get_num_equiv_bool_func(n, True))//2\n"
      "[A317794(n) for n in range(0, 10)]"
    ),
  },
  "A000618": {
    "title": "Nondegenerate Boolean functions (NP classes of exactly n vars).",
    "gap": "OEIS has a(n)=A000616(n)-A000616(n-1) but no program.",
    "uses": "get_num_equiv_bool_func from A000370 (= A000616 for n>=0)",
    "formula": None,
    "program": (
      "(Python)\n"
      "# Using function get_num_equiv_bool_func from A000370.\n"
      "def A000618(n): return 2 if n==0 else get_num_equiv_bool_func(n) - "
      "get_num_equiv_bool_func(n-1)\n"
      "[A000618(n) for n in range(0, 10)]"
    ),
  },
  "A000654": {
    "title": "Invertible Boolean functions of n variables.",
    "gap": "OEIS has only a b-file (to n=7); no formula, no program.",
    "uses": "necklace helpers e, g (as defined in A000370)",
    "formula": (
      "a(n) is the number of double cosets H \\ Sym(2^n) / H, where "
      "H = C_2 wr S_n (order 2^n*n!) acts on the hypercube GF(2)^n as its "
      "symmetry group (variable permutations and complementations).  By "
      "Frobenius, a(n) = Sum_tau b(tau)^2 * z(tau) / |H|^2, where the sum is "
      "over cycle types tau of the induced permutations of the 2^n points, "
      "b(tau) = #{g in H : g has hypercube cycle type tau}, and "
      "z(tau) = Prod_i i^(m_i) * m_i! is the Sym(2^n)-centralizer order of "
      "tau.  The distribution b is obtained per conjugacy class of H by "
      "splitting each length-k cycle into positive/negative signed cycles "
      "(contributing e(d) resp. g(d) cycles, combined by the lcm/gcd Harary "
      "product) -- see also Schwob (2025) on double-coset enumeration."
    ),
    "program": (
      "(Python)\n"
      "from sympy import mobius\n"
      "from sympy.utilities.iterables import partitions\n"
      "from math import gcd, lcm, factorial, prod\n"
      "def A000654(n):\n"
      "    # e, g: cycles of a positive / negative signed k-cycle on its subcube (as in A000370)\n"
      "    e = lambda k: sum((1<<d)*mobius(k//d) for d in range(1,k+1) if k%d==0)//k\n"
      "    g = lambda m: sum((1<<(d//2))*mobius(m//d) for d in range(1,m+1) if m%d==0 and m//2%d!=0)//m\n"
      "    def har(a, b):                       # Harary product of cycle types (length -> count)\n"
      "        if not a or not b: return dict(a or b)\n"
      "        o = {}\n"
      "        for i, x in a.items():\n"
      "            for j, y in b.items(): o[lcm(i,j)] = o.get(lcm(i,j), 0) + gcd(i,j)*x*y\n"
      "        return o\n"
      "    def hpow(m, t):\n"
      "        r = {}\n"
      "        for _ in range(t): r = har(r, m)\n"
      "        return r\n"
      "    H = factorial(n) << n; dist = {}\n"
      "    for c in partitions(n):              # conjugacy class: c = {cycle length: multiplicity}\n"
      "        combos = [({}, 1)]\n"
      "        for k, mk in c.items():          # split mk k-cycles into a positive, mk-a negative\n"
      "            pos = {d: e(d) for d in range(1, k+1) if k % d == 0}\n"
      "            neg = {d: g(d) for d in range(1, 2*k+1) if 2*k % d == 0 and k % d != 0}\n"
      "            loc = [(har(hpow(pos, a), hpow(neg, mk-a)), (2*k)**mk*factorial(a)*factorial(mk-a)) for a in range(mk+1)]\n"
      "            combos = [(har(mo, mo2), ce*ce2) for mo, ce in combos for mo2, ce2 in loc]\n"
      "        for mo, ce in combos:            # class size H/centralizer, keyed by hypercube cycle type\n"
      "            key = tuple(sorted(mo.items())); dist[key] = dist.get(key, 0) + H//ce\n"
      "    return sum(v*v*prod(l**m*factorial(m) for l, m in k) for k, v in dist.items())//(H*H)\n"
      "[A000654(n) for n in range(1, 8)]"
    ),
  },
}

# Cycle-index entries deliberately without a compact proposal: the cycle index
# of GL(n,2) / AGL(n,2) (Fripertinger/Kung) has no elegant one-liner, so the
# readable implementation in this file is the reference and no terse OEIS
# program is proposed.  A000613 = A000585/2 is already noted on OEIS.
NO_COMPACT_PROPOSAL = ("A000585", "A000613", "A000214", "A053037", "A000614")


def print_proposals() -> None:
  """Print the OEIS submission proposals in copy-pasteable %F/%o form."""
  for aid, p in PROPOSALS.items():
    print(f"{aid}  {p['title']}")
    print(f"  gap: {p['gap']}")
    if p.get("uses"):
      print(f"  uses: {p['uses']}")
    if p.get("formula"):
      print("  %F (proposed formula):")
      print(f"    {p['formula']}")
    if p.get("program"):
      print("  %o (proposed program):")
      for line in str(p["program"]).splitlines():
        print(f"    {line}")
    print()
  print(
    "No compact proposal (cycle index of GL/AGL(n,2), see Fripertinger): "
    + ", ".join(NO_COMPACT_PROPOSAL)
  )


def verify_proposals() -> None:
  """Execute each proposed program verbatim and check it against OEIS DATA.

  Guarantees the terse submission code is correct (not merely the readable
  reference), reconstructing the cross-referenced hub functions the programs
  assume are already present on the target OEIS pages.
  """
  def _split(aid: str) -> tuple[str, str]:
    # (setup run as statements, final bare-list expression to eval) -- OEIS
    # programs end in a list, not a print() call.
    lines = [
      l for l in str(PROPOSALS[aid]["program"]).splitlines() if l.strip() != "(Python)"
    ]
    return "\n".join(lines[:-1]), lines[-1]

  # Hub namespace: the functions the referencing programs import "from Axxxxxx".
  ns: dict[str, object] = {}
  exec(  # A000370 publishes get_num_equiv_bool_func; A317794/A000618 reuse it.
    "import math, operator, functools\n"
    "from sympy import mobius\n"
    "def partition_lin(n, d, depth=0):\n"
    "  if d == depth:\n"
    "    if n==0: yield ()\n"
    "  else: yield from (item + (i,) for i in range(n+1)"
    " for item in partition_lin(n-i*(depth+1), d, depth=depth+1))\n"
    "def get_num_equiv_bool_func(n, sc=False):\n"
    "  def e(k): return sum((1<<d)*mobius(k//d) for d in range(1, k+1) if k % d == 0)//k\n"
    "  def g(two_k): return sum((1<<(d//2))*mobius(two_k//d) for d in range(1, two_k+1)"
    " if two_k % d == 0 and two_k//2 % d != 0)//two_k\n"
    "  return sum(math.factorial(n)*(1<<n)//functools.reduce(operator.mul,"
    " (math.factorial(ji)*(2*(n-i))**ji for i, ji in enumerate(j)), 1)*sum(functools.reduce("
    "operator.mul, (0 if sc and d&1 else 1<<x for d, x in a), 1) for a in ([[(1,1)]] if n==0"
    " else functools.reduce(lambda x, y: [[(math.lcm(p, q), math.gcd(p, q)*ip*jq)"
    " for p, ip in a for q, jq in b] for a in x for b in y], ([[(d, e(d)) for d in range(1, i+1)"
    " if i % d ==0], [(d, g(d)) for d in range(1, 2*i+1) if 2*i % d == 0 and i % d != 0]]"
    " for i in range(1, n+1) for _ in range(j[n-i]))))) for j in partition_lin(n, n))"
    "//(math.factorial(n)*(1<<n))\n",
    ns,
  )
  # A000612 publishes a(n) (its compact proposal); A003180 reuses it.
  exec(_split("A000612")[0], ns)

  expected = {
    "A000612": [a000612(n) for n in range(13)],
    "A000133": [a000133(n) for n in range(1, 12)],
    "A001320": [a001320(n) for n in range(1, 12)],
    "A000231": [a000231(n) for n in range(0, 11)],
    "A000371": [a000371(n) for n in range(0, 11)],
    "A003180": [a003180(n) for n in range(0, 11)],
    "A317794": [a317794(n) for n in range(0, 10)],
    "A000618": [a000618(n) for n in range(0, 10)],
    "A000654": [a000654(n) for n in range(1, 8)],
  }
  for aid, want in expected.items():
    setup, expr = _split(aid)
    local = dict(ns)
    exec(setup, local)
    assert eval(expr, local) == want, aid


def st_dag_rows(nmax: int) -> list[list[int]]:
  """Rows 1 through nmax for labeled DAGs with one source and one sink."""
  if nmax < 1:
    raise ValueError("nmax must be >= 1")

  def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
      if a:
        for j, b in enumerate(q):
          if b:
            out[i + j] += a * b
    return out

  # B counts DAGs with one source; the list index is the vertex count.
  B = [[], [1]]
  rows = [[1]]
  incoming = [[]] + [[0] + [math.comb(r, k) for k in range(1, r + 1)]
                     for r in range(1, nmax)]
  powers = [[1] for _ in range(nmax)]
  for n in range(2, nmax + 1):
    source = [0] * (math.comb(n, 2) + 1)
    both = [0] * len(source)
    for r in range(1, n):
      s = n - r
      powers[r] = multiply(powers[r], incoming[r])
      sign = (-1)**(s - 1) * math.comb(n, s)
      for k, a in enumerate(multiply(B[r], powers[r])):
        source[k] += sign * a
        both[k] += sign * s * a
    B.append(source)
    rows.append(both)
  return rows


def _print_st_dag_oeis(nmax: int, bfile=None) -> None:
  """Print the submission fields and optionally write the flattened b-file."""
  from inspect import getsource

  rows = st_dag_rows(nmax)
  terms = [v for row in rows for v in row]
  data = []
  length = 0
  for term in terms:
    s = str(term)
    extra = len(s) + (2 if data else 0)
    if length + extra > 260:
      break
    length += extra
    data.append(s)
  if bfile is not None:
    # Write only to a new file, with ASCII and a final blank line.
    with bfile.open("x", encoding="ascii", newline="\n") as file:
      for i, term in enumerate(terms, 1):
        file.write(f"{i} {term}\n")
      file.write("\n")

  print("KEY      dag-one-source-one-sink")
  print("NAME     Triangle read by rows: T(n,k) is the number of acyclic "
        "digraphs on n labeled vertices with k arcs, exactly one source "
        "and exactly one sink, for n >= 1 and 0 <= k <= binomial(n,2).")
  print("OFFSET   1,3")
  print("DATA     " + ", ".join(data))
  short = " (short prefix; increase --rows)" if len(data) == len(terms) else ""
  print(f"NTERMS   {len(data)} terms, {length} characters{short}")
  print("NOTES    For your COMMENTS, in your own words:")
  print("NOTES    - n=1: the lone vertex is both source and sink.")
  print("NOTES    - For n>1 the endpoints are distinct; labels are not fixed.")
  print("NOTES    - Choosing s sinks leaves a DAG counted by B(n-s,x); "
        "each chosen sink needs a nonempty set of predecessors among the "
        "other vertices. The factor s selects exactly one sink by inclusion-exclusion.")
  print("NOTES    - Credit: A350487 gives the one-source polynomial recurrence, "
        "and Andrew Howroyd's program in A165950 gives P(n,1). "
        "Figure 7 of the Genitrini-Pepin-Viola preprint tabulates the same triangle.")
  print("FORMULA  Let B(n,x) = Sum_{k=0..binomial(n,2)} A350487(n,k)*x^k.")
  print("FORMULA  B(1,x) = P(1,x) = 1. For n >= 2, B(n,x) = "
        "Sum_{s=1..n-1} (-1)^(s-1)*binomial(n,s)*((1+x)^(n-s)-1)^s*B(n-s,x).")
  print("FORMULA  For n >= 2, P(n,x) = Sum_{s=1..n-1} "
        "(-1)^(s-1)*s*binomial(n,s)*((1+x)^(n-s)-1)^s*B(n-s,x).")
  print("FORMULA  T(n,k) = [x^k] P(n,x).")
  authors = "A. Genitrini, M. Pépin, and A. Viola"
  title = ("Unlabelled ordered DAGs and labelled DAGs: constructive enumeration "
           "and uniform random sampling")
  print(f'LINK     {authors}, <a href="https://doi.org/10.1016/j.procs.2021.11.057">{title}</a>, '
        "Procedia Computer Science 195 (2021), 468-477.")
  print(f'LINK     {authors}, <a href="https://hal.sorbonne-universite.fr/hal-03029381v2/document">'
        f"{title}</a>, HAL preprint hal-03029381v2, Figure 7.")
  print("LINK     Marcel et al., <a href=\"https://mathoverflow.net/q/395095\">"
        "Is there a formula for the number of st-dags (DAG with 1 source and 1 sink) "
        "with n vertices?</a>")
  print("XREF     Row sums give A165950. The unlabeled version is A350491.")
  print("XREF     T(n,n-1) = T(n,binomial(n,2)) = A000142(n). Cf. A081064, A350487.")
  print("KEYWORD  nonn,tabf")
  print("EXAMPLE  Triangle begins:")
  for row in rows[:5]:
    print("EXAMPLE  " + ", ".join(map(str, row)) + ";")
  print("PROG     (Python)")
  print("PROG     import math")
  for line in getsource(st_dag_rows).rstrip().splitlines():
    print("PROG     " + line)
  print("PROG     [v for row in st_dag_rows(8) for v in row]")
  if bfile is not None:
    print(f"B-FILE   {bfile} (rows 1..{nmax}, flattened indices 1..{len(terms)})")


def _main() -> None:
  import argparse
  from pathlib import Path

  parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
  mode = parser.add_mutually_exclusive_group()
  mode.add_argument("--proposals", action="store_true", help="Show the Boolean-function proposals.")
  mode.add_argument("--oeis", choices=("dag-one-source-one-sink",),
                    help="Generate submission fields for a new sequence.")
  parser.add_argument("--rows", type=int, help="Number of DAG rows to compute (default: 10).")
  parser.add_argument("--bfile", type=Path, help="Write the DAG terms to a new b-file.")
  args = parser.parse_args()
  if args.oeis:
    rows = 10 if args.rows is None else args.rows
    if rows < 2:
      parser.error("--rows must be at least 2")
    try:
      _print_st_dag_oeis(rows, args.bfile)
    except OSError as error:
      parser.error(str(error))
    return
  if args.rows is not None or args.bfile is not None:
    parser.error("--rows and --bfile require --oeis")
  verify()
  verify_proposals()
  print("All assertions passed (full OEIS DATA range for every sequence).")
  print(
    "Formula/partition code: A000133, A001320, A000612, A000610, A000616, "
    "A000370, A003180, A000231, A000371, A000618, A317794"
  )
  print(
    "Group-theoretic cycle index: A000585/A000613 (GL), A000214/A053037/A000614 (AG), "
    "A000654 (hyperoctahedral double cosets)"
  )
  print("OEIS submission proposals verified: " + ", ".join(PROPOSALS))
  if args.proposals:
    print()
    print_proposals()


if __name__ == "__main__":
  _main()
