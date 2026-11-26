"""Presentation-only names for the independently checked arithmetic interface.

The six data records still specify every original equation.  ``Determined``
is notation for their literal singleton subtype, not a new carrier or an
unconstrained value.  The ordinary Source/Native type, uniqueness and
kernel checks must be rerun after this transformation.
"""
import re


DETERMINED = ('local notation "Determined(" A "," expected ")" => '
              '{value : A // value = expected}\n\n')
ACCESSOR = re.compile(
    r'\(fun ((?:(?!=>).)*?)=> \(@arithmeticData'
    r'(?P<path>(?:\.arithmeticPrefix)*)\.(?P<field>\w+)([^()]*)\)\.val\)', re.S)
PROGRAM = re.compile(
    r'\(arithmeticData(?P<path>(?:\.arithmeticPrefix)*)\.(?P<field>\w+)\.val\)')


def determined_records(text):
    """Factor the common subtype, retaining each exact right-hand expression."""
    start = text.index('structure PublicationArithmeticData1 where')
    end = text.index('def arithmeticData :', start)
    records = text[start:end]
    pattern = re.compile(r'\{value : ([^\n]+?) //\n\s*value = \(')
    matches = list(pattern.finditer(records))
    # Only value fields use this form; program fields retain their equations.
    assert len(matches) >= 70, len(matches)
    for match in reversed(matches):
        depth, position = 1, match.end()
        while depth:
            depth += (records[position] == '(') - (records[position] == ')')
            position += 1
        assert records[position] == '}', records[position:position+30]
        expression = records[match.end():position-1]
        records = (records[:match.start()]+'Determined('+match[1]+', '+
                   expression+')'+records[position+1:])
    return text[:start]+DETERMINED+records+text[end:]


def readable_theorems(theorems):
    """Return identical accessor abbreviations for Challenge and native Solution."""
    accessors = {}
    def replace(match):
        name = match['field']
        expression = match[0]
        previous = accessors.setdefault(name, expression)
        assert previous == expression, ('Ambiguous accessor', name)
        return 'Values.'+name
    result = [PROGRAM.sub(replace, ACCESSOR.sub(replace, theorem)) for theorem in theorems]
    # Prefix aliases make each field's declaration readable without flattening
    # or otherwise changing the six already verified carrier records.
    aliases = []
    for level in range(1, 7):
        aliases.append('abbrev Values.data'+str(level)+' := arithmeticData'+'.arithmeticPrefix'*(6-level))
    aliases.append('')
    for name, expression in accessors.items():
        for level in range(1, 7):
            expression = expression.replace('arithmeticData'+'.arithmeticPrefix'*(6-level)+'.',
                                            'Values.data'+str(level)+'.')
        expression = expression.removeprefix('(').removesuffix(')')
        aliases.append('abbrev Values.'+name+' := '+expression)
    aliases.append('')
    # Preserve layout-sensitive let/by terms and the mathematical grouping.
    # Shortening is by shared definitions, never by line minification.
    return '\n'.join(aliases)+'\n', result
