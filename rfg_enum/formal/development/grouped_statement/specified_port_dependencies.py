"""Author-approved, fail-closed dependency audit for fully specified values.

Only the current arithmetic record may depend on the five independently
specified literal carrier records. Exact source registration, typed native
satisfaction/uniqueness, self-reference rejection and cycle rejection are
mandatory. This changes no Lean statement, proof, kernel or Comparator.
"""
from collections import Counter

AUTHORIZATION = '2026-11-07: Yes—allow the checked dependency DAG'
S, F = 'ReducibleFlow.Statement.', 'ReducibleFlow.Formal.'
ARITHMETIC_CARRIERS = {F + name for name in (
    'finListing', 'permutationOrbitSetoid', 'sigmaListing', 'sccSetoid', 'graphFamilyPlainSetoid')}
CURRENT_PORTS = {
    'rooted': set(),
    'structure': {F + name for name in ('finListing', 'permutationOrbitSetoid',
        'protectedOptionLabels', 'rootedFamilySetoid', 'sccSetoid', 'sigmaListing')} |
        {S + name for name in ('barePoleAction', 'ueeSetoid', 'selfcoreCount', 'flatStrongNumber')},
    'arithmetic': {S + 'publicationArithmetic'} | ARITHMETIC_CARRIERS,
}
CURRENT_CONCRETE_RECORDS = {
    'rooted': set(),
    'structure': {F + name for name in ('finListing', 'permutationOrbitSetoid', 'sigmaListing')},
    'arithmetic': ARITHMETIC_CARRIERS,
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dependency_order(edges):
    """Dependencies precede their users; reject unknown nodes and all cycles."""
    nodes = set(edges)
    require(all(set(deps) <= nodes for deps in edges.values()), 'Unknown dependency node')
    require(all(node not in deps for node, deps in edges.items()), 'Self-dependent specification')
    pending, result = set(nodes), []
    while pending:
        ready = sorted(node for node in pending if not set(edges[node]) & pending)
        require(bool(ready), 'Cyclic specified-value dependency')
        result.extend(ready)
        pending.difference_update(ready)
    return result


def audit_port_dependencies(subject, data, bindings):
    require(subject in CURRENT_PORTS, 'Unknown interface subject')
    require(data['no_unregistered_computational_holes'] is True, 'Unchecked computational hole')
    expected = CURRENT_PORTS[subject]
    names = [row['implementation'] for row in bindings]
    require(set(names) == expected and len(names) == len(expected), 'Missing, duplicate or unexpected port binding')
    holes = data['registered_complete_value_holes']
    concrete = data.get('registered_concrete_records', [])
    require(len(holes) == len(set(holes)) and len(concrete) == len(set(concrete)), 'Duplicated source port')
    require(not set(holes) & set(concrete), 'Port has two source classifications')
    require(set(holes) | set(concrete) == expected, 'Binding/source inventory mismatch')
    require(set(concrete) == CURRENT_CONCRETE_RECORDS[subject], 'Literal carrier classification changed')
    edges = {}
    for row in bindings:
        name = row['implementation']
        require(row['typed_satisfaction_and_uniqueness_checked'] is True, 'Unproved satisfaction or uniqueness')
        for field in ('specification', 'satisfaction', 'uniqueness'):
            require(isinstance(row[field], str) and bool(row[field]), 'Missing typed proof/specification name')
        closure = row['specification_closure']
        require(closure['permitted_axioms_only'] is True, 'Unaudited specification closure')
        declarations = [item['name'] for item in closure['declarations']]
        require(all(count == 1 for count in Counter(declarations).values()), 'Duplicate closure declaration')
        # Python's string sets are case-sensitive: PublicationArithmetic is
        # a type, not the implementation value publicationArithmetic.
        edges[name] = sorted(expected & set(declarations))
    order = dependency_order(edges)
    intended = {name: [] for name in expected}
    if subject == 'arithmetic':
        intended[S + 'publicationArithmetic'] = sorted(ARITHMETIC_CARRIERS)
    require(edges == intended, 'Unapproved specified-value dependency shape')
    return dict(authorization=AUTHORIZATION, vertices=sorted(expected), edges=edges,
        dependency_first_order=order, literal_carrier_records=sorted(concrete),
        complete_value_holes=sorted(holes), all_typed_satisfaction_and_uniqueness_checked=True,
        exact_source_registration_checked=True, self_dependencies_rejected=True,
        cycles_rejected=True, exact_current_dependency_shape_checked=True)
