Caller constructed parent reads source binding passed; whole scopes partial.
Traceback (most recent call last):
  File "/tmp/lnf-caller-constructed-parent-reads-register.py", line 20, in <module>
    result=json.loads(Path('.lnf-grind/result.json').read_text());cp=result['checkpoint'];assert cp['verified']
KeyError: 'checkpoint'
