"""Cheap delimiter preflight; Lean parsing and proof checks remain mandatory."""

def check(text, label):
    stack=[]
    comment=0
    string=False
    line_comment=False
    i=0
    while i<len(text):
        pair=text[i:i+2]
        char=text[i]
        if line_comment:
            line_comment=char!='\n'
        elif comment:
            if pair=='/-':
                comment+=1
                i+=1
            elif pair=='-/':
                comment-=1
                i+=1
        elif string:
            if char=='\\':
                i+=1
            elif char=='"':
                string=False
        elif pair=='--':
            line_comment=True
            i+=1
        elif pair=='/-':
            comment=1
            i+=1
        elif char=='"':
            string=True
        elif char in '([{':
            stack.append((char,i))
        elif char in ')]}':
            assert stack and stack[-1][0]=='([{'[')]}'.index(char)], (label,'unmatched closing',text.count('\n',0,i)+1)
            stack.pop()
        i+=1
    assert not comment and not string, (label,'unfinished comment or string')
    assert not stack, (label,'unclosed delimiter',[(char,text.count('\n',0,pos)+1) for char,pos in stack])
