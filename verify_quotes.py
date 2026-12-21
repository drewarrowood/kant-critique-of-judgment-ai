#!/usr/bin/env python3
"""verify_quotes.py — check every quotation in the repo's Markdown files against the sources on disk.
German quotes use „...“; English quotes attributed to a translation on disk use "...".
Sources: Kant's works in /workspace/kant-seed/sources/; the logic and spacetime shelf and the shelf of critics, biology and physics in
/workspace/kant-likeness/sources/{logic,spacetime,critics,biology,physics}/.
A „...“ quotation is a Kant quotation unless its citation names a shelf file (logic/..., spacetime/..., critics/..., biology/..., physics/..., computability/..., interlocutors/... or kant-corpus/...; Kant quotations from kant-corpus/ are checked against that shelf file);
a "..." quotation is checked when it is attributed to Bernard (Kant) or to a shelf file/author.
Every checked quotation must also occur inside the cited file lines L (with one line of tolerance).
Normalization: whitespace collapsed; Gutenberg emphasis '=' and '_' removed; inline markers |p.l| and
footnote markers #n# removed; AA line prefixes 'AA V 123:04 |' removed; double spaces in OCR collapsed;
line-end hyphenation ('-\n', soft hyphen U+00AC used as hyphen in the Riemann transcription, U+00AD) joined;
Markdown emphasis backticks removed from quotations.
Also flags A/B page citations presented as verified."""
import re, glob, os, json, sys
SRC='/workspace/kant-seed/sources/'
SHELF='/workspace/kant-likeness/sources/'
ROOT=os.path.dirname(os.path.abspath(__file__))

def norm(s):
    s=s.replace('\u00ad','').replace('`','')
    s=re.sub(r'\u00ac\s*\n\s*','',s)
    s=re.sub(r'\u2e17\s*\n\s*','',s)  # Fraktur line-end hyphen in IA OCR texts
    s=re.sub(r'(\w)-\n\s*(\w)',r'\1\2',s)
    s=re.sub(r'\|\d+\.\d+\|',' ',s)
    s=re.sub(r'#\d+#',' ',s)
    s=re.sub(r'^AA \S+ \S+ \|',' ',s,flags=re.M)
    s=s.replace('=','').replace('_','')
    s=re.sub(r'\*\)',' ',s)
    s=re.sub(r'(\w)- (\w)',r'\1\2',s)
    s=s.replace('\u2019',"'").replace('\u2018',"'")
    s=re.sub(r'\s+',' ',s)
    s=re.sub(r'\s+([,.;:!?])',r'\1',s)
    return s.strip()

def lines_of(path):
    return open(path,encoding='utf-8').read().split('\n')

kant={}
for f in sorted(glob.glob(SRC+'*.txt')):
    kant[os.path.basename(f)]=norm(open(f,encoding='utf-8').read())
shelf_paths={}
for f in sorted(glob.glob(SHELF+'logic/*.txt')+glob.glob(SHELF+'spacetime/*.txt')+glob.glob(SHELF+'critics/*.txt')+glob.glob(SHELF+'biology/*.txt')+glob.glob(SHELF+'physics/*.txt')+glob.glob(SHELF+'computability/*.txt')+glob.glob(SHELF+'interlocutors/*.txt')+glob.glob(SHELF+'kant-corpus/*.txt')):
    shelf_paths[os.path.basename(os.path.dirname(f))+'/'+os.path.basename(f)]=f
de_all=' '.join(v for k,v in kant.items() if k.startswith('de-'))
en_all=' '.join(v for k,v in kant.items() if k.startswith('en-'))

SHELF_RE=re.compile(r'((?:logic|spacetime|critics|biology|physics|computability|interlocutors|kant-corpus)/[\w.\-]+\.txt)')
L_RE=re.compile(r'\bL(\d+)(?:[\u2013-](\d+))?')

def cite_after(t, end, limit=420):
    """Citation span after a quotation: up to the closing parenthesis of the citation, or limit."""
    tail=t[end:end+limit]
    # stop at paragraph end
    p=tail.find('\n\n')
    if p!=-1: tail=tail[:p]
    # keep only the citation parenthesis that follows the quotation (nested parentheses allowed)
    s=tail.lstrip()
    if s.startswith('('):
        depth=0
        for i,ch in enumerate(s):
            if ch=='(': depth+=1
            elif ch==')':
                depth-=1
                if depth==0:
                    return s[:i+1]
    return tail

def in_lines(path, a, b, q):
    L=lines_of(path)
    seg=norm('\n'.join(L[max(0,a-2):b+1]))
    return q in seg or q.rstrip('.,;:!? ') in seg

def contains(text, q):
    return q in text or (len(q.rstrip('.,;:!? '))>2 and q.rstrip('.,;:!? ') in text)

files=sorted(glob.glob(ROOT+'/**/*.md',recursive=True))
res={'de':[], 'en':[], 'shelf':[], 'ab':[]}
for f in files:
    t=open(f,encoding='utf-8').read()
    rel=os.path.relpath(f,ROOT)
    last_shelf=None
    # ---- „...“ quotations
    for m in re.finditer(r'\u201e(.+?)\u201c', t, flags=re.S):
        q=m.group(1); nq=norm(q)
        tail=cite_after(t, m.end())
        sm=SHELF_RE.search(tail)
        if sm is None and re.match(r'\s*\((?:ebenda|ibid\.)', tail) and last_shelf:
            sm=last_shelf
        if sm and sm.group(1) in shelf_paths:
            last_shelf=sm
            path=shelf_paths[sm.group(1)]
            ok=contains(norm(open(path,encoding='utf-8').read()), nq)
            lm=L_RE.search(tail[sm.end():] if hasattr(sm,'end') and sm.string is tail else tail)
            loc=None
            if lm:
                a=int(lm.group(1)); b=int(lm.group(2) or a)
                loc=in_lines(path,a,b,nq); ok = ok and loc
            else:
                ok=False
            res['shelf'].append({'file':rel,'src':sm.group(1),'L':lm.group(0) if lm else None,'quote':q[:90],'ok':ok})
        else:
            ok=contains(de_all,nq)
            res['de'].append({'file':rel,'quote':q[:90],'ok':ok})
    # ---- "..." quotations
    for m in re.finditer(r'(?<![\w])"([^"\n]+?)"', t):
        q=m.group(1); nq=norm(q)
        tail=cite_after(t, m.end(), 300)
        sm=SHELF_RE.search(tail)
        if sm is None and re.match(r'\s*\((?:ebenda|ibid\.)', tail) and last_shelf:
            sm=last_shelf
        para=t[m.end():m.end()+220].split('\n\n')[0]
        if sm and sm.group(1) in shelf_paths:
            last_shelf=sm
            path=shelf_paths[sm.group(1)]
            ok=contains(norm(open(path,encoding='utf-8').read()), nq)
            lm=L_RE.search(tail[sm.end():] if sm.string is tail else tail)
            if lm:
                a=int(lm.group(1)); b=int(lm.group(2) or a)
                ok = ok and in_lines(path,a,b,nq)
            else:
                ok=False
            res['shelf'].append({'file':rel,'src':sm.group(1),'L':lm.group(0) if lm else None,'quote':q[:90],'ok':ok})
        elif re.search(r'Abbott|Meiklejohn|Bernard|Carus', para) and 'own translation' not in para[:160]:
            ok=contains(en_all,nq)
            res['en'].append({'file':rel,'quote':q[:90],'ok':ok})
    for m in re.finditer(r'\b[AB]\s?\d{1,3}\b(?!\d|:)', t):
        ctx=t[max(0,m.start()-60):m.end()+40].replace('\n',' ')
        res['ab'].append({'file':rel,'hit':m.group(0),'ctx':ctx})

df=[x for x in res['de'] if not x['ok']]; ef=[x for x in res['en'] if not x['ok']]; sf=[x for x in res['shelf'] if not x['ok']]
print(f"Kant German quotations: {len(res['de'])}, mismatches: {len(df)}")
for x in df: print('  DE MISS', x['file'], '|', x['quote'])
print(f"Kant English quotations attributed to translations on disk (Bernard): {len(res['en'])}, mismatches: {len(ef)}")
for x in ef: print('  EN MISS', x['file'], '|', x['quote'])
print(f"Shelf quotations (logic, spacetime, critics, biology, physics, computability, interlocutors, kant-corpus) (verbatim + cited file line L): {len(res['shelf'])}, mismatches: {len(sf)}")
for x in res['shelf']:
    print('  ', 'OK  ' if x['ok'] else 'MISS', x['file'], x['src'], x['L'], '|', x['quote'])
print(f"A/B-like page tokens: {len(res['ab'])}")
for x in res['ab']: print('  AB?', x['file'], x['hit'], '|', x['ctx'])
json.dump(res, open(os.path.join(ROOT,'quote-check.json'),'w'), ensure_ascii=False, indent=1)
sys.exit(1 if df or ef or sf else 0)
