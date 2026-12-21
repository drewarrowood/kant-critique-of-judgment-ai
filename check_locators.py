#!/usr/bin/env python3
"""For every German quotation „...“, read the citation in the following parenthesis and check that the
quoted text occurs at the cited file line(s) L, and that the AA page matches. Normalized texts cached per file."""
import re,glob,os,sys
SRC='/workspace/kant-seed/sources/'
ROOT=os.path.dirname(os.path.abspath(__file__))
def norm(s):
    s=re.sub(r'\|\d+\.\d+\|',' ',s); s=re.sub(r'#[0-9A-Za-z]+#',' ',s)
    s=re.sub(r'^AA \S+ \S+ \|',' ',s,flags=re.M)
    s=s.replace('=','').replace('_','').replace('+',''); s=re.sub(r'\*\)',' ',s)
    s=re.sub(r'\s+([,.;:!?])',r'\1',s)
    return re.sub(r'\s+',' ',s).strip()
files={os.path.basename(f):open(f,encoding='utf-8').read().split('\n') for f in glob.glob(SRC+'de-*.txt')}
normed={k:norm('\n'.join(v)) for k,v in files.items()}
ok=bad=noloc=0
for f in sorted(glob.glob(ROOT+'/**/*.md',recursive=True)):
    t=open(f,encoding='utf-8').read()
    for m in re.finditer(r'„([^„“]+?)“', t, flags=re.S):
        q=norm(m.group(1)).rstrip('.,;:!? ')
        tail=t[m.end():m.end()+260]
        pm=re.match(r'\s*\(([^)]*)\)', tail)
        cite=pm.group(1) if pm else ''
        # citation may follow after short connective text; look for L within 160 chars
        lm=re.search(r'L(\d+)(?:[–-](\d+))?', tail[:200])
        if not lm:
            noloc+=1; print('NOLOC', os.path.relpath(f,ROOT), q[:60]); continue
        owners=[k for k,v in normed.items() if q in v and not k.endswith(('-pg6343.txt','-pg30821.txt','-pg41197.txt','-pg6342.txt'))]
        if len(owners)!=1:
            bad+=1; print('OWNER?', os.path.relpath(f,ROOT), owners, q[:60]); continue
        src=owners[0]
        a=int(lm.group(1)); b=int(lm.group(2) or a)
        lines=files[src]
        seg=norm('\n'.join(lines[max(0,a-2):b+1]))
        good = q in seg
        aa=re.search(r'AA ([IVX]+) (\d+)', tail[:200])
        if good and aa:
            vol,pg=aa.group(1),int(aa.group(2))
            ctx='\n'.join(lines[max(0,a-14):b+3])
            if src.endswith(('pg49543.txt','pg55925.txt')):
                pages=[int(x) for x in re.findall(r'\|(\d+)\.\d+\|', ctx)]
                good = pg in pages or (pages and min(abs(pg-x) for x in pages)<=1)
            else:
                good = re.search(r'AA '+vol+' 0*%d[: ]'%pg, ctx) is not None
        if good: ok+=1
        else:
            bad+=1; print('LOC?', os.path.relpath(f,ROOT), src, tail[:90].replace('\n',' '), '|', q[:60])
print(f'located quotes checked: {ok} ok, {bad} doubtful, {noloc} without L in citation')
