"""Normalize only the reviewed parser grouping and Field-binder alpha rename."""
import re

def normalize(text,review,module):
    repair=review['parser_and_binder_repair_999']
    assert repair['only_parenthesization_and_bound_Field_identifier_rename'] and not repair['limits_changed']
    if module=='WordHashCommonBackendRAMWordTransfer':
        text=text.replace(repair['old_record_rhs'],repair['new_record_rhs'])
    if module in repair['alpha_modules']:
        text=re.sub(r'(?<![A-Za-z0-9_.])source(?![A-Za-z0-9_])','field',text)
    if module=='WordHashCommonBackendRAMCandidateProgram' and 'reference_record_grouping_1008' in review:
        grouping=review['reference_record_grouping_1008']
        assert grouping['proof_reference_parenthesization_only']
        text=text.replace(grouping['old'],grouping['new'])
    return text
