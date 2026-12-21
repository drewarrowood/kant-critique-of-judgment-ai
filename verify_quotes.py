#!/usr/bin/env python3
"""verify_quotes.py — check every quotation in the repo's Markdown files against the sources on disk.
German quotes use „...“; English quotes attributed to a translation on disk use "...".
Normalization: whitespace collapsed; Gutenberg emphasis '=' and '_' removed; inline markers |p.l| and
footnote markers #n# removed; AA line prefixes 'AA V 123:04 |' removed; double spaces in OCR collapsed.
Also flags A/B page citations presented as verified."""
import re, glob, os, json, sys
SRC='/workspace/kant-seed/sources/'
ROOT=os.path.dirname(os.path.abspath(__file__))
def norm(s):
    s=s.replace('\u00ad','')
    s=re.sub(r'\|\d+\.\d+\|',' ',s)
    s=re.sub(r'#\d+#',' ',s)
    s=re.sub(r'^AA \S+ \S+ \|',' ',s,flags=re.M)
    s=s.replace('=','').replace('_','')
    s=re.sub(r'\*\)',' ',s)
    s=re.sub(r'(\w)- (\w)',r'\1\2',s)
    s=s.replace('’',"'").replace('‘',"'")
    s=re.sub(r'\s+',' ',s)
    s=re.sub(r'\s+([,.;:!?])',r'\1',s)
    return s.strip()
corpus={}
for f in sorted(glob.glob(SRC+'*.txt')):
    corpus[os.path.basename(f)]=norm(open(f,encoding='utf-8').read())
de_all=' '.join(v for k,v in corpus.items() if k.startswith('de-'))
en_all=' '.join(v for k,v in corpus.items() if k.startswith('en-'))
files=sorted(glob.glob(ROOT+'/**/*.md',recursive=True))
res={'de':[], 'en':[], 'ab':[]}
for f in files:
    t=open(f,encoding='utf-8').read()
    rel=os.path.relpath(f,ROOT)
    for m in re.finditer(r'„(.+?)“', t, flags=re.S):
        q=m.group(1)
        # strip trailing punctuation differences: compare as-is, also without trailing punctuation
        nq=norm(q)
        ok = nq in de_all
        if not ok:
            nq2=nq.rstrip('.,;:!? ')
            ok = len(nq2)>3 and nq2 in de_all
        res['de'].append({'file':rel,'quote':q[:90],'ok':ok})
    # English quotes followed within 200 chars by an attribution to a named translation file
    for m in re.finditer(r'(?<![\w])"([^"\n]+?)"', t):
        after=t[m.end():m.end()+220]
        if re.search(r'Abbott|Meiklejohn|Bernard|Carus', after.split('\n\n')[0]) and 'own translation' not in after[:160]:
            nq=norm(m.group(1)); ok = nq in en_all or nq.rstrip('.,;:!? ') in en_all
            res['en'].append({'file':rel,'quote':m.group(1)[:90],'ok':ok})
    for m in re.finditer(r'\b[AB]\s?\d{1,3}\b(?!\d|:)', t):
        ctx=t[max(0,m.start()-60):m.end()+40].replace('\n',' ')
        res['ab'].append({'file':rel,'hit':m.group(0),'ctx':ctx})
df=[x for x in res['de'] if not x['ok']]; ef=[x for x in res['en'] if not x['ok']]
print(f"German quotations: {len(res['de'])}, mismatches: {len(df)}")
for x in df: print('  DE MISS', x['file'], '|', x['quote'])
print(f"English quotations attributed to translations on disk: {len(res['en'])}, mismatches: {len(ef)}")
for x in ef: print('  EN MISS', x['file'], '|', x['quote'])
print(f"A/B-like page tokens: {len(res['ab'])}")
for x in res['ab']: print('  AB?', x['file'], x['hit'], '|', x['ctx'])
json.dump(res, open(os.path.join(ROOT,'..','kpv-quote-check.json'),'w'), ensure_ascii=False, indent=1)
sys.exit(1 if df or ef else 0)
