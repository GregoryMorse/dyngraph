"""Keep computational instances literal; only proposition instances may be holes."""


def classify_instance_body(declaration, compiled_kind):
    result = dict(declaration)
    if result['kind'] == 'instance' and compiled_kind == 'definition':
        result['kind'] = 'computational_instance'
        result['text'] = result['original_text']
    return result
