#!/usr/bin/env python3
"""anchor.py <file> <regex> [context] — find a phrase across line breaks; print file line and Akademie locator.
For inline-paginated Gutenberg files (|p.l|), print nearest markers before/after."""
import sys, re, os
SRC='/workspace/kant-seed/sources/'
def norm(s):
    s=s.replace('=','')
    return s
f, pat = sys.argv[1], sys.argv[2]
ctx = int(sys.argv[3]) if len(sys.argv)>3 else 0
lines = open(SRC+f if not f.startswith('/') else f, encoding='utf-8').read().split('\n')
# build text with mapping to (line, pos)
buf=[]; mp=[]
for i,l in enumerate(lines):
    t=l
    if buf: buf.append(' ')
    for ch in t:
        buf.append(ch); mp.append(i+1)
    mp.append(i+1)
text=''.join(buf)
# normalized with index map
nt=[]; nmap=[]
for j,ch in enumerate(text):
    if ch in '=_': continue
    nt.append(ch); nmap.append(j)
nt=''.join(nt)
inline = any(re.search(r'\|\d+\.\d+\|', l) for l in lines)
for m in re.finditer(pat, nt, flags=re.I|re.S):
    s=nmap[m.start()]; e=nmap[m.end()-1]
    sl=mp[s]; el=mp[e]
    def loc(ln):
        l=lines[ln-1]
        mm=re.match(r'^(AA \S+ \d+:\S+) \|', l)
        return mm.group(1) if mm else ''
    if inline:
        pre=[(k+1,re.findall(r'\|\d+\.\d+\|',lines[k])) for k in range(max(0,sl-8),sl)]
        pre=[(k,x) for k,x in pre if x]
        pb = pre[-1][1][-1]+'@L'+str(pre[-1][0]) if pre else ''
        print(f'L{sl}-{el}  prev-marker {pb}')
    else:
        print(f'L{sl}-{el}  {loc(sl)} .. {loc(el)}')
    for k in range(sl-ctx, el+ctx):
        if 1<=k<=len(lines): print(f'   {k}: {lines[k-1]}')
