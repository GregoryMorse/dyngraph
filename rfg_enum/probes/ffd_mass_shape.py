"""Mass-only focus-shape DP for the zero-extra-label frontier."""

from functools import lru_cache
from math import comb, factorial

from rfg_enum import core as c


def _add(table, key, value):
    if not value:
        return
    new = table.get(key, 0) + value
    if new:
        table[key] = new
    else:
        table.pop(key, None)


@lru_cache(None)
def _mass_category_transitions(category, multiplicity, targets,
                               return_eligible):
    """Exact homogeneous-class transition, without unused first moments."""
    if not multiplicity:
        return (((0, 0, 0, 0), 0, 1),)
    shoots_return = category >= 2
    if category % 2 == 0:
        edges = ((0, 1), (1, (1 << targets) - 1)) if targets else ((0, 1),)
    else:
        edges = ((1, 1 << targets),)
    cells = tuple(((2 if shoots_return or bit else 0) + positive,
                   bit, edge_mass)
                  for positive, edge_mass in edges
                  for bit in ((0, 1) if return_eligible and
                              not shoots_return else (0,)))
    out = {}
    for allocation in c._ffdp_comp_table(multiplicity, len(cells)):
        counts = [0, 0, 0, 0]
        return_edges = 0
        mass = c._ffdp_multinom(multiplicity, allocation)
        for take, (category_out, bit, edge_mass) in zip(allocation, cells):
            if take:
                counts[category_out] += take
                return_edges += bit * take
                mass *= edge_mass ** take
        _add(out, (tuple(counts), return_edges), mass)
    return tuple((counts, returns, mass) for (counts, returns), mass
                 in out.items())


@lru_cache(None)
def _mass_population_transitions(counts, targets, return_eligible):
    states = {((0, 0, 0, 0), 0): 1}
    for category, multiplicity in enumerate(counts):
        if not multiplicity:
            continue
        rows = _mass_category_transitions(category, multiplicity,
                                          targets, return_eligible)
        nxt = {}
        for (prior, prior_return), prior_mass in states.items():
            for added, added_return, added_mass in rows:
                key = (tuple(prior[i] + added[i] for i in range(4)),
                       prior_return + added_return)
                _add(nxt, key, prior_mass * added_mass)
        states = nxt
    return tuple((output, returns, mass) for (output, returns), mass
                 in states.items())


@lru_cache(None)
def _joint_mass_transitions(previous, old, targets_u, targets_np,
                            regime):
    """Compose two population kernels once, before repeated shape states.

    The full Cartesian product is independent of cone masks, remaining free
    labels, and accumulated degree.  Equal output-class/return-edge rows
    are summed here rather than repeatedly in every DP layer.
    """
    prior_rows = _mass_population_transitions(
        previous, targets_u, regime == 'U')
    older_rows = _mass_population_transitions(
        old, targets_u + targets_np, regime in ('U', 'P'))
    out = {}
    for pc, prin, pmult in prior_rows:
        for oc, orin, omult in older_rows:
            merged = (pc[0] + oc[0], pc[1] + oc[1],
                      pc[2] + oc[2], pc[3] + oc[3])
            _add(out, (merged, prin + orin), pmult * omult)
    return tuple((merged, returns, mult)
                 for (merged, returns), mult in out.items())


@lru_cache(None)
def mass_tree(child_count, free_count, return_flag, predecessors,
              tree_orbits=False):
    """Retain four classes and quotient rooted-tree automorphisms."""
    n, ff, rf = child_count, free_count, int(bool(return_flag))
    if ff < rf or len(predecessors) != n:
        raise ValueError((n, ff, rf, predecessors))
    tree_children = None
    tree_shapes = None
    root_children = None
    if tree_orbits:
        children_mask = 0
        for mask in predecessors:
            children_mask |= mask
        tree_children = tuple(tuple(i for i in range(n) if mask >> i & 1)
                              for mask in predecessors)
        root_children = tuple(i for i in range(n)
                              if not (children_mask >> i & 1))

        @lru_cache(None)
        def shape(node):
            return tuple(sorted(shape(child) for child in
                                tree_children[node]))

        tree_shapes = tuple(shape(i) for i in range(n))

    @lru_cache(None)
    def canonical_pair(previous_mask, old_mask):
        if not tree_orbits:
            return previous_mask, old_mask
        colors = tuple(1 if previous_mask >> i & 1 else
                       2 if old_mask >> i & 1 else 0
                       for i in range(n))
        code_cache = {}

        def colored_code(node):
            if node not in code_cache:
                code_cache[node] = (
                    colors[node],
                    tuple(sorted((tree_shapes[child], colored_code(child))
                                 for child in tree_children[node])))
            return code_cache[node]

        new_previous = new_old = 0

        def assign(source, target):
            nonlocal new_previous, new_old
            if colors[source] == 1:
                new_previous |= 1 << target
            elif colors[source] == 2:
                new_old |= 1 << target
            source_children = sorted(tree_children[source],
                                     key=lambda i: (tree_shapes[i],
                                                    colored_code(i)))
            target_children = sorted(tree_children[target],
                                     key=lambda i: (tree_shapes[i], i))
            for child_source, child_target in zip(source_children,
                                                  target_children):
                assert tree_shapes[child_source] == tree_shapes[child_target]
                assign(child_source, child_target)

        source_roots = sorted(root_children,
                              key=lambda i: (tree_shapes[i],
                                             colored_code(i)))
        target_roots = sorted(root_children,
                              key=lambda i: (tree_shapes[i], i))
        for source, target in zip(source_roots, target_roots):
            assert tree_shapes[source] == tree_shapes[target]
            assign(source, target)
        return new_previous, new_old
    all_cones = (1 << n) - 1
    zero = (0, 0, 0, 0)
    start = (0, 0, zero, zero, ff - rf, rf, 0, 0, 0)
    layers = [{} for _ in range(n + ff + 1)]
    layers[0][start] = 1
    result = {}
    for placed, states in enumerate(layers):
        for key, mass in states.items():
            (previous_cones, old_cones, previous, old,
             unplaced, return_state, degree, return_in, return_out) = key
            placed_cones = previous_cones | old_cones
            if (placed_cones == all_cones and unplaced == 0
                    and return_state != 1):
                counts = tuple(previous[i] + old[i]
                               for i in range(4))
                positive = counts[1] + counts[3]
                output = (degree, return_in, return_out,
                          counts[2] + counts[3])
                _add(result, output, mass << positive)
                continue

            first = (placed_cones == 0 and not any(previous)
                     and not any(old) and return_state != 2)
            candidates = [j for j in range(n)
                          if (all_cones & ~placed_cones) >> j & 1
                          and not (predecessors[j] & ~placed_cones)]
            no_previous_free = not first and not any(previous)
            if no_previous_free:
                candidates = [j for j in candidates
                              if predecessors[j] & previous_cones]
            max_free = 0 if no_previous_free else unplaced
            for subset in range(1 << len(candidates)):
                selected = [candidates[i]
                            for i in range(len(candidates))
                            if subset >> i & 1]
                selected_mask = c._FFDP._m(selected)
                for fresh in range(max_free + 1):
                    return_choices = ((0, 1) if return_state == 1
                                      and not no_previous_free else (0,))
                    for place_return in return_choices:
                        if not selected and not fresh and not place_return:
                            continue
                        increment = len(selected) + fresh + place_return
                        if first:
                            if any(predecessors[j] for j in selected):
                                continue
                            next_previous, next_old = canonical_pair(
                                selected_mask, placed_cones)
                            new_key = (
                                next_previous, next_old,
                                (fresh, 0, 0, 0), zero,
                                unplaced - fresh,
                                2 if place_return else return_state,
                                degree + increment, return_in,
                                return_out | place_return)
                            _add(layers[placed + increment], new_key,
                                 mass * comb(unplaced, fresh))
                            continue

                        plain = single = late = 0
                        for j in selected:
                            preds = predecessors[j]
                            if preds & previous_cones:
                                if preds.bit_count() == 1:
                                    single += 1
                                else:
                                    plain += 1
                            else:
                                late += 1
                        r_terms = (
                            ((1, 'U', 0), (1, 'U', 1),
                             (-1, 'P', 0), (-1, 'P', 1))
                            if place_return else ((1, '-', 0),))
                        for eligible_u, eligible_np, degree_cones, sign0 \
                                in c._ffdp_cone_regimes(
                                    plain, single, late):
                            for cell in c._ffdp_comp_table(fresh, 4):
                                u0, u1, p0, p1 = cell
                                sign1 = sign0 * (-1) ** (p0 + p1)
                                picker = c._ffdp_multinom(fresh, cell)
                                targets_u = eligible_u + u0 + u1
                                targets_np = eligible_np + p0 + p1
                                degree_add = degree_cones + u1 + p1
                                for rsign, regime, rout in r_terms:
                                    scale = (sign1 * rsign
                                             * comb(unplaced, fresh)
                                             * picker)
                                    if not scale:
                                        continue
                                    next_previous, next_old = canonical_pair(
                                        selected_mask, placed_cones)
                                    for merged, rin_add, mult in \
                                            _joint_mass_transitions(
                                                previous, old, targets_u,
                                                targets_np, regime):
                                        new_key = (
                                            next_previous, next_old,
                                            (fresh, 0, 0, 0), merged,
                                            unplaced - fresh,
                                            2 if place_return or
                                            return_state == 2 else
                                            return_state,
                                            degree + degree_add
                                            + (rout if place_return else 0),
                                            return_in + rin_add,
                                            return_out | (
                                                rout if place_return
                                                else 0))
                                        _add(layers[placed + increment],
                                             new_key, mass * mult * scale)
    return result


@lru_cache(None)
def mass_tree_star(child_count, free_count, return_flag):
    """Orbit-quotient the star focus tree by permutations of its cones.

    All predecessor masks are zero, so cone labels are exchangeable at every
    layer.  Counts of previous/old cones replace their bitmasks; selecting
    ``s`` of the remaining cones receives its exact binomial multiplicity.
    """
    n, ff, rf = child_count, free_count, int(bool(return_flag))
    if ff < rf:
        raise ValueError((n, ff, rf))
    zero = (0, 0, 0, 0)
    start = (0, 0, zero, zero, ff - rf, rf, 0, 0, 0)
    layers = [{} for _ in range(n + ff + 1)]
    layers[0][start] = 1
    result = {}
    for placed, states in enumerate(layers):
        for key, mass in states.items():
            (previous_cones, old_cones, previous, old,
             unplaced, return_state, degree, return_in, return_out) = key
            placed_cones = previous_cones + old_cones
            if (placed_cones == n and unplaced == 0
                    and return_state != 1):
                counts = tuple(previous[i] + old[i]
                               for i in range(4))
                positive = counts[1] + counts[3]
                output = (degree, return_in, return_out,
                          counts[2] + counts[3])
                _add(result, output, mass << positive)
                continue

            first = (placed_cones == 0 and not any(previous)
                     and not any(old) and return_state != 2)
            no_previous_free = not first and not any(previous)
            max_cones = 0 if no_previous_free else n - placed_cones
            max_free = 0 if no_previous_free else unplaced
            for selected_count in range(max_cones + 1):
                select_weight = comb(n - placed_cones, selected_count)
                for fresh in range(max_free + 1):
                    return_choices = ((0, 1) if return_state == 1
                                      and not no_previous_free else (0,))
                    for place_return in return_choices:
                        if not selected_count and not fresh and \
                                not place_return:
                            continue
                        increment = selected_count + fresh + place_return
                        if first:
                            new_key = (
                                selected_count, placed_cones,
                                (fresh, 0, 0, 0), zero,
                                unplaced - fresh,
                                2 if place_return else return_state,
                                degree + increment, return_in,
                                return_out | place_return)
                            _add(layers[placed + increment], new_key,
                                 mass * select_weight
                                 * comb(unplaced, fresh))
                            continue

                        r_terms = (
                            ((1, 'U', 0), (1, 'U', 1),
                             (-1, 'P', 0), (-1, 'P', 1))
                            if place_return else ((1, '-', 0),))
                        for eligible_u, eligible_np, degree_cones, sign0 \
                                in c._ffdp_cone_regimes(
                                    0, 0, selected_count):
                            for cell in c._ffdp_comp_table(fresh, 4):
                                u0, u1, p0, p1 = cell
                                sign1 = sign0 * (-1) ** (p0 + p1)
                                picker = c._ffdp_multinom(fresh, cell)
                                targets_u = eligible_u + u0 + u1
                                targets_np = eligible_np + p0 + p1
                                degree_add = degree_cones + u1 + p1
                                for rsign, regime, rout in r_terms:
                                    scale = (sign1 * rsign
                                             * select_weight
                                             * comb(unplaced, fresh)
                                             * picker)
                                    if not scale:
                                        continue
                                    for merged, rin_add, mult in \
                                            _joint_mass_transitions(
                                                previous, old, targets_u,
                                                targets_np, regime):
                                        new_key = (
                                            selected_count,
                                            placed_cones,
                                            (fresh, 0, 0, 0), merged,
                                            unplaced - fresh,
                                            2 if place_return or
                                            return_state == 2 else
                                            return_state,
                                            degree + degree_add
                                            + (rout if place_return else 0),
                                            return_in + rin_add,
                                            return_out | (
                                                rout if place_return
                                                else 0))
                                        _add(layers[placed + increment],
                                             new_key, mass * mult * scale)
    return result


@lru_cache(None)
def eligible_assembly(child_count, free_count, embedded_bits,
                      return_flag, required):
    """Same key/message interface as the first-moment assembly."""
    n = child_count
    if required >> n:
        raise ValueError((n, required))
    embedded = embedded_bits.bit_count()
    portals = n - embedded
    required_embedded = (required & embedded_bits).bit_count()
    required_portal = (required & ~embedded_bits).bit_count()

    def choose(total, selected):
        return comb(total, selected) if 0 <= selected <= total else 0

    out = {}
    for shape in (c._ff_rooted_tree_shapes(n + 1) if n else (None,)):
        if n:
            targets, (n00, n01, n10, n11) = \
                c._ff_shape_focus_data(shape)
        else:
            targets, n00, n01, n10, n11 = (), 0, 0, 0, 0
        exits = n10 + n11
        eligible = 0
        for pin in range(required_portal, portals + 1):
            pout = portals - pin
            eligible += (
                choose(portals - required_portal,
                       pin - required_portal)
                * choose(embedded - required_embedded,
                         exits - pin - required_embedded)
                * choose(exits - pin, n11 - pin)
                * choose(n - exits - pout, n01 - pout))
        if not eligible:
            continue
        if n:
            shape_factor, rem = divmod(
                factorial(n00) * factorial(n01)
                * factorial(n10) * factorial(n11),
                c._ff_shape_aut(shape))
            assert rem == 0
        else:
            shape_factor = 1
        predecessors = [0] * n
        for i, target in enumerate(targets):
            if target >= 0:
                predecessors[target] |= 1 << i
        if not any(predecessors):
            shape_mass = mass_tree_star(n, free_count, return_flag)
        else:
            shape_mass = mass_tree(
                n, free_count, return_flag, tuple(predecessors),
                tree_orbits=True)
        for (degree, rin, rout, opened), mass in shape_mass.items():
            key = (degree, required, rin, rout, opened)
            _add(out, key, mass * eligible * shape_factor)
    return {key: (mass, 0, 0, 0, 0, 0, 0)
            for key, mass in out.items() if mass}
