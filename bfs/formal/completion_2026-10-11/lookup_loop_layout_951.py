"""Normalize only the reviewed invalid grouped-field spelling from first source."""
def normalize(text,review,module):
    if module!='WordHashCommonBackendRAMLookupCycle':
        return text
    correction=review['reviewed_field_layout_951']
    assert correction['attempt']==951 and correction['only_splits_the_two_intended_Register_fields']
    assert not correction['theorem_header_or_runtime_definition_changed'] and not correction['limits_changed']
    old='  left right : WordHashCommonPrimitive.Register\n'
    new='  left : WordHashCommonPrimitive.Register\n  right : WordHashCommonPrimitive.Register\n'
    assert correction['old']==old and correction['new']==new
    assert text.count(old)+text.count(new)==1
    return text.replace(old,new)
