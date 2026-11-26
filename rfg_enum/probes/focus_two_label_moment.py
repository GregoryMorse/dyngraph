"""Second-moment focus-tree layer DP for two labeled extra vertices.

This extends the production one-label sufficient-statistic DP from first
moments to the 25/81 moments needed by two labeled extras.  The eight input
populations are previous/old times ordinary/return times zero/positive.
Only the finite moment tensor is stored, never a positive-degree partition.
"""

from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import hashlib
import json
import os
import time

from rfg_enum import core as c


PAIR_INDEX = tuple(tuple(
    min(left, right) * 8
    - min(left, right) * (min(left, right) - 1) // 2
    + abs(left - right)
    for right in range(8)) for left in range(8))
# _fresh creates only previous-category zero; _advance moves all older
# populations to categories 4..7. Thus categories 1..3 stay empty by induction.
ACTIVE_CATEGORIES = (0, 4, 5, 6, 7)


def _add(out, key, message, scale=1):
    old = out.get(key)
    if old is None:
        out[key] = [scale * message[0],
                    [scale * value for value in message[1]],
                    [scale * value for value in message[2]],
                    [scale * value for value in message[3]]]
        return
    old[0] += scale * message[0]
    for target, source in zip(old[1:], message[1:]):
        for index, value in enumerate(source):
            if value:
                target[index] += scale * value


@lru_cache(None)
def _multinomial(counts):
    if any(value < 0 for value in counts):
        return 0
    result = factorial(sum(counts))
    for count in counts:
        result //= factorial(count)
    return result


def _marked(counts, cells, selected, power):
    remaining = list(counts)
    for position in selected:
        remaining[position] -= 1
    if any(value < 0 for value in remaining):
        return 0
    result = _multinomial(tuple(remaining))
    for count, (_out, _ret, mass, _three, _seven) in \
            zip(remaining, cells):
        result *= mass ** count
    for position in selected:
        result *= cells[position][power]
    return result


@lru_cache(None)
def class_transitions(category, count, targets, return_eligible):
    """Reserve zero, one, or two tagged free vertices in one input class."""
    shoots_return = category >= 2
    is_zero = category % 2 == 0
    edge_cells = ((True, 1, 1, 1),)
    if is_zero:
        if targets:
            edge_cells += ((False, (1 << targets) - 1,
                            4 ** targets - 1, 8 ** targets - 1),)
    else:
        edge_cells = ((False, 1 << targets,
                       4 ** targets, 8 ** targets),)
    return_bits = ((0, 1) if return_eligible and not shoots_return
                   else (0,))
    cells = []
    for remains_zero, mass, three, seven in edge_cells:
        for return_bit in return_bits:
            out_return = shoots_return or bool(return_bit)
            out_category = (2 if out_return else 0) \
                + (0 if remains_zero else 1)
            cells.append((out_category, return_bit, mass, three, seven))
    merged = {}
    for counts in c._ffdp_comp_table(count, len(cells)):
        mass = _marked(counts, cells, (), 3)
        if not mass:
            continue
        out_counts = tuple(sum(n for n, cell in zip(counts, cells)
                               if cell[0] == h) for h in range(4))
        return_edges = sum(n * cell[1] for n, cell in zip(counts, cells))
        first3 = [0] * 4
        first7 = [0] * 4
        pair = [0] * 16
        for j, cell in enumerate(cells):
            h = cell[0]
            first3[h] += _marked(counts, cells, (j,), 3)
            first7[h] += _marked(counts, cells, (j,), 4)
            for k, other in enumerate(cells):
                pair[4 * h + other[0]] += \
                    _marked(counts, cells, (j, k), 3)
        key = (out_counts, return_edges)
        prior = merged.get(key)
        if prior is None:
            merged[key] = (mass, first3, first7, pair)
        else:
            prior_mass, prior3, prior7, prior_pair = prior
            merged[key] = (
                prior_mass + mass,
                [x + y for x, y in zip(prior3, first3)],
                [x + y for x, y in zip(prior7, first7)],
                [x + y for x, y in zip(prior_pair, pair)],
            )
    return tuple((key[0], key[1], mass, tuple(first3), tuple(first7),
                  tuple(pair))
                 for key, (mass, first3, first7, pair) in merged.items())


def _fresh(count, mass):
    p3 = (mass * count,) + (0,) * 7
    pair = [0] * 36
    pair[0] = mass * count * (count - 1)
    return mass, p3, p3, tuple(pair)


@lru_cache(65536)
def _advance(message, options, fresh):
    mass, p3, p7, pair = message
    factors = tuple(option[2] for option in options)
    factor_product = prod(factors)
    except_one = tuple(factor_product // value for value in factors)
    total_mass = mass * factor_product
    out3 = [0] * 4
    out7 = [0] * 4
    outpair = [[0] * 4 for _ in range(4)]
    for g in ACTIVE_CATEGORIES:
        option = options[g]
        other = except_one[g]
        if p3[g]:
            for h, value in enumerate(option[3]):
                if value:
                    out3[h] += p3[g] * value * other
        if p7[g]:
            for h, value in enumerate(option[4]):
                if value:
                    out7[h] += p7[g] * value * other
        if pair[PAIR_INDEX[g][g]]:
            for h in range(4):
                for k in range(4):
                    value = option[5][4 * h + k]
                    if value:
                        outpair[h][k] += pair[PAIR_INDEX[g][g]] * value * other
    for g in ACTIVE_CATEGORIES:
        for j in ACTIVE_CATEGORIES:
            if j <= g:
                continue
            value = pair[PAIR_INDEX[g][j]]
            if not value:
                continue
            other = except_one[g] // factors[j]
            left = options[g][3]
            right = options[j][3]
            for h, left_value in enumerate(left):
                if left_value:
                    for k, right_value in enumerate(right):
                        if right_value:
                            contribution = value * left_value \
                                * right_value * other
                            outpair[h][k] += contribution
                            outpair[k][h] += contribution
    new3 = [total_mass * fresh] + [0] * 3 + out3
    new7 = [total_mass * fresh] + [0] * 3 + out7
    newpair = [0] * 36
    newpair[0] = total_mass * fresh * (fresh - 1)
    for h in range(4):
        newpair[PAIR_INDEX[0][h + 4]] = fresh * out3[h]
        for k in range(h, 4):
            newpair[PAIR_INDEX[h + 4][k + 4]] = outpair[h][k]
    out_counts_list = [0, 0, 0, 0]
    for option in options:
        a, b, c, d = option[0]
        out_counts_list[0] += a
        out_counts_list[1] += b
        out_counts_list[2] += c
        out_counts_list[3] += d
    out_counts = tuple(out_counts_list)
    return (out_counts, sum(option[1] for option in options),
            (total_mass, tuple(new3), tuple(new7), tuple(newpair)))


def _terminal(message, counts):
    mass, p3, p7, pair = message
    factors = tuple(1 if i % 2 == 0 else 2 for i in range(8))
    threes = tuple(3 if i % 2 == 0 else 4 for i in range(8))
    sevens = tuple(7 if i % 2 == 0 else 8 for i in range(8))

    def others(*selected):
        left = list(counts)
        for position in selected:
            left[position] -= 1
        if any(value < 0 for value in left):
            return 0
        result = 1
        for n, factor in zip(left, factors):
            result *= factor ** n
        return result

    total_mass = mass * others()
    first = [0, 0]
    same = [0, 0]
    distinct = [[0, 0], [0, 0]]
    for g in ACTIVE_CATEGORIES:
        side = 1 if g % 4 >= 2 else 0
        first[side] += p3[g] * threes[g] * others(g)
        same[side] += p7[g] * sevens[g] * others(g)
        for j in ACTIVE_CATEGORIES:
            if j < g:
                continue
            other_side = 1 if j % 4 >= 2 else 0
            contribution = pair[PAIR_INDEX[g][j]] \
                * threes[g] * threes[j] * others(g, j)
            distinct[side][other_side] += contribution
            if j != g:
                distinct[other_side][side] += contribution
    return (total_mass, first[0], first[1],
            15 * same[0] + distinct[0][0], distinct[0][1],
            15 * same[1], distinct[1][1])


@lru_cache(None)
def tree(c_count, free_count, return_flag, predecessor_masks):
    """Packed two-label counterpart of ``core._ffdp_stat_tree``."""
    rflag = 1 if return_flag else 0
    nf = free_count - rflag
    if nf < 0 or len(predecessor_masks) != c_count:
        raise ValueError((c_count, free_count, rflag, predecessor_masks))
    cache_dir_name = os.environ.get("RFG_TREE_CACHE_DIR")
    cache_path = None
    cache_key = ["moment-tree-v1", c_count, free_count, rflag,
                 list(predecessor_masks)]
    if cache_dir_name:
        digest = hashlib.sha256(json.dumps(cache_key).encode()).hexdigest()
        cache_path = Path(cache_dir_name) / ("tree_" + digest + ".json")
        if cache_path.exists():
            payload = json.loads(cache_path.read_text(encoding="utf-8"))
            if payload["key"] != cache_key:
                raise ValueError(("tree checkpoint key mismatch", cache_path))
            return {(tuple(state), tuple(counts)): tuple(vec)
                    for state, counts, vec in payload["rows"]}
    zero_counts = (0, 0, 0, 0)
    all_cones = (1 << c_count) - 1
    start = (0, 0, zero_counts, zero_counts,
             nf, 1 if rflag else 0, 0, 0, 0)
    layers = [dict() for _ in range(c_count + free_count + 1)]
    layers[0][start] = (1, (0,) * 8, (0,) * 8, (0,) * 36)
    result = {}
    trace = (os.environ.get("RFG_TRACE_TREE_271")
             and (c_count, free_count, rflag) == (2, 7, 1))
    for placed, states in enumerate(layers):
        layer_started = time.perf_counter() if trace else 0
        if trace:
            print("TREE_BEGIN", predecessor_masks, placed,
                  "STATES", len(states), flush=True)
        for key, message in states.items():
            frozen_message = (message[0],
                              *(tuple(vector) for vector in message[1:]))
            (prevc, oldc, prev_counts, old_counts,
             unplaced, rstat, d, rin, rd) = key
            placedc = prevc | oldc
            if placedc == all_cones and unplaced == 0 and rstat != 1:
                counts = prev_counts + old_counts
                out_key = ((d, rin, rd),
                           (counts[0] + counts[1] + counts[4] + counts[5],
                            counts[2] + counts[3] + counts[6] + counts[7]))
                packed = _terminal(message, counts)
                prior = result.get(out_key, (0,) * 7)
                result[out_key] = tuple(x + y for x, y in zip(prior, packed))
                continue
            first = (placedc == 0 and not any(prev_counts)
                     and not any(old_counts) and rstat != 2)
            available = all_cones & ~placedc
            candidates = [j for j in range(c_count)
                          if available >> j & 1
                          and not (predecessor_masks[j] & ~placedc)]
            no_prev_free = (not first) and not any(prev_counts)
            if no_prev_free:
                candidates = [j for j in candidates
                              if predecessor_masks[j] & prevc]
            kfmax = 0 if no_prev_free else unplaced
            for bits in range(1 << len(candidates)):
                selected = [candidates[j] for j in range(len(candidates))
                            if bits >> j & 1]
                selected_mask = c._FFDP._m(selected)
                for fresh in range(kfmax + 1):
                    for pr in ((0, 1) if rstat == 1 and not no_prev_free
                               else (0,)):
                        if not selected and fresh == 0 and not pr:
                            continue
                        if first:
                            if any(predecessor_masks[j] for j in selected):
                                continue
                            weight = comb(unplaced, fresh)
                            new_mass = message[0] * weight
                            increment = len(selected) + fresh + pr
                            next_key = (
                                selected_mask, placedc,
                                (fresh, 0, 0, 0), zero_counts,
                                unplaced - fresh, 2 if pr else rstat,
                                d + increment, rin, rd | (1 if pr else 0))
                            _add(layers[placed + increment], next_key,
                                 _fresh(fresh, new_mass))
                            continue
                        n_plain = n_single = n_late = 0
                        for j in selected:
                            pred = predecessor_masks[j]
                            if pred & prevc:
                                if c._bit_count(pred) == 1:
                                    n_single += 1
                                else:
                                    n_plain += 1
                            else:
                                n_late += 1
                        r_terms = ([(1, "U", 0), (1, "U", 1),
                                    (-1, "P", 0), (-1, "P", 1)]
                                   if pr else [(1, "-", 0)])
                        for t_u, t_np, dd0, sign0 in c._ffdp_cone_regimes(
                                n_plain, n_single, n_late):
                            for picker in c._ffdp_comp_table(fresh, 4):
                                u0, u1, p0, p1 = picker
                                sign1 = sign0 * (-1) ** (p0 + p1)
                                scale0 = comb(unplaced, fresh) \
                                    * _multinomial(picker) * sign1
                                eligible_u = t_u + u0 + u1
                                eligible_np = t_np + p0 + p1
                                dd1 = dd0 + u1 + p1
                                for sign_r, regime, dr in r_terms:
                                    scale = scale0 * sign_r
                                    if not scale:
                                        continue
                                    prev_eligible = regime == "U"
                                    old_eligible = regime in ("U", "P")
                                    families = tuple(class_transitions(
                                        i % 4,
                                        (prev_counts + old_counts)[i],
                                        eligible_u if i < 4 else
                                        eligible_u + eligible_np,
                                        prev_eligible if i < 4 else
                                        old_eligible) for i in range(8))
                                    for options in product(*families):
                                        out_counts, rinadd, new_message = \
                                            _advance(frozen_message, options, fresh)
                                        increment = len(selected) + fresh + pr
                                        next_key = (
                                            selected_mask, placedc,
                                            (fresh, 0, 0, 0), out_counts,
                                            unplaced - fresh,
                                            2 if (pr or rstat == 2) else rstat,
                                            d + dd1 + (dr if pr else 0),
                                            rin + rinadd,
                                            rd | (dr if pr else 0))
                                        _add(layers[placed + increment],
                                             next_key, new_message, scale)
        if trace:
            print("TREE_END", predecessor_masks, placed,
                  "SECONDS", round(time.perf_counter()
                                   - layer_started, 3), flush=True)
    completed = {key: vec for key, vec in result.items() if any(vec)}
    if cache_path is not None:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "key": cache_key,
            "rows": [[state, counts, vec]
                     for (state, counts), vec in completed.items()],
        }
        temporary = cache_path.with_suffix(".tmp." + str(os.getpid()))
        temporary.write_text(json.dumps(payload), encoding="utf-8")
        os.replace(temporary, cache_path)
    return completed
