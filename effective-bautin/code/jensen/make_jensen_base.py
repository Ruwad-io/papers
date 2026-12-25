"""Builds jensen_base.py from src/cert.py (unchanged up to the first localisation pass).
Changes: run -> run_loc; early failures return a 4-tuple; after pass 1 two checks are added
(U and m have no zero on |r| <= y0) and the function returns (out, e, loc1, ok)."""
import sys, pathlib
src = pathlib.Path(sys.argv[1]).read_text().splitlines()
end = next(i for i, l in enumerate(src) if l.strip() == "loc1 = localize(L)")
body = src[:end + 1] + src[end + 1:end + 3]          # loc1 line + its check (2 lines)
txt = "\n".join(body)
assert txt.count("def run(") == 1
txt = txt.replace("def run(", "def run_loc(")
txt = txt.replace("return out, False", "return out, None, None, False")
txt += '''
    y0 = loc1["y0"]
    check("U nonzero on |r| <= y0", Uhat(y0) - 1 < 1)
    check("m nonzero on |r| <= y0", mhat(y0) - 1 < 1)
    out.update(L=L, y0=y0, q=loc1["qs"])
    return out, e, loc1, all(c for _, c in CHECKS)
'''
pathlib.Path(sys.argv[2]).write_text(txt + "\n")
print("jensen_base.py written; cert.py lines used:", end + 3)
