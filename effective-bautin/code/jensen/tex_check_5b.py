"""Syntax check of K without compilation (adapted from J/referee/tex_check.py).
Usage: python3 tex_check_5b.py DIR   (DIR holds main.tex and sections/)"""
import re, sys
D = sys.argv[1].rstrip('/') + '/'
files = [D+'main.tex'] + [D+'sections/'+s for s in ['radius.tex','cubic.tex','lienard.tex','radius.bib.tex','cubic.bib.tex','lienard.bib.tex']]
txt = "\n".join(open(f).read() for f in files)
body = re.sub(r'(?<!\\)%.*', '', txt)
labels = re.findall(r'\\label\{([^}]+)\}', body)
dup = sorted({l for l in labels if labels.count(l) > 1})
refs = set()
for m in re.findall(r'\\(?:c|C)?ref\{([^}]+)\}|\\eqref\{([^}]+)\}', body):
    for g in m:
        for r in g.split(','):
            r = r.strip()
            if r: refs.add(r)
missing = sorted(r for r in refs if r not in labels)
cites = set()
for m in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}', body):
    cites |= {c.strip() for c in m.split(',')}
bibs = set(re.findall(r'\\bibitem\{([^}]+)\}', body))
stack, err = [], []
for m in re.finditer(r'\\(begin|end)\{([^}]+)\}', body):
    if m.group(1) == 'begin': stack.append(m.group(2))
    elif not stack or stack[-1] != m.group(2): err.append(m.group(2)); break
    else: stack.pop()
br = body.count('{') - body.count('}') - body.count('\\{') + body.count('\\}')
dollars = len(re.findall(r'(?<!\\)\$', body)) % 2
bad = [w for w in ['human review', 'formally verified', 'machine-checked', 'no human expert', 'specialist should'] if w in txt.lower()]
print(f"labels={len(labels)} dup={dup} missing_refs={missing} missing_cites={sorted(cites-bibs)} env_err={err} open_envs={stack} brace_balance={br} odd_dollars={dollars} forbidden={bad}")
