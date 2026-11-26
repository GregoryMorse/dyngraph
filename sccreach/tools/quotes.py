"""Quote anchoring: normalized claim quotes must occur in the journal TeX.

Both the TeX and the quote are reduced to lower-case alphanumerics after
dropping typesetting commands and logical/relational symbols, so a quote is
matched on its words and variable names. A quote may join several fragments of
the source with " ... "; each fragment must occur.
"""
import re

# commands whose only effect is typesetting, and relation symbols that the
# quotes write in ASCII (<-, <=, !=, \\) or omit
DROP = (r"emph|textit|textbf|texttt|textsc|text|mathrm|mathit|mathcal|mathbb|mathsf|"
        r"operatorname|mathtt|left|right|leftarrow|gets|rightarrow|to|quad|qquad|ldots|"
        r"dots|cdots|bigl|bigr|Bigl|Bigr|Big|big|le|leq|ge|geq|ne|neq|setminus|emptyset|wedge|land|"
        r"vee|lor|lvert|rvert|displaystyle|allowbreak|limits|equiv|mid|State|Statex|"
        r"EndIf|EndWhile|EndFor|Comment|Set|Id|Fn|smash|substack|hspace|textbackslash")


def norm(s):
    s = re.sub(r"(?<!\\)%.*", "", s)
    s = re.sub(r"\\(?:cite|ref|eqref|label|footnote)\{[^}]*\}", "", s)
    s = re.sub(r"\\lstinline\|([^|]*)\|", r"\1", s)
    s = re.sub(r"\\xrightarrow\{\\smash\{\*\}\}", "", s)
    s = re.sub(r"\\not\s*\\in(?![A-Za-z])", "notin", s)
    s = re.sub(r"\\frac\{([^{}]*)\}\{([^{}]*)\}", r"\1/\2", s)
    s = s.replace("\\Union", "cup")
    s = s.replace("\\\\", " ").replace("\\{", "{").replace("\\}", "}")
    s = re.sub(r"\\(?:" + DROP + r")(?![A-Za-z])", "", s)
    s = re.sub(r"[<>]=?|->|<-|=>|!=", "", s)
    s = re.sub(r"[^A-Za-z0-9]+", "", s)
    return s.lower()


def parts(quote):
    return [p for p in quote.split(" ... ") if p.strip()]


def missing_fragments(quote, tex_norm):
    return [p.strip() for p in parts(quote) if norm(p) not in tex_norm]
