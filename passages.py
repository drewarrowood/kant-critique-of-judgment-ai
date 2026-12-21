#!/usr/bin/env python3
"""passages.py file a b : print lines a..b with computed Akademie locator of the line start.
Inline markers |p.l| mark the START of Akademie line l (the text right after the marker)."""
import sys,re
SRC='/workspace/kant-seed/sources/'
f,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
lines=open(SRC+f,encoding='utf-8').read().split('\n')
inline=any(re.search(r'\|\d+\.\d+\|',l) for l in lines)
cur=None
for i,l in enumerate(lines,1):
    start=cur
    if inline:
        s=l.lstrip()
        ms=list(re.finditer(r'\|(\d+)\.(\d+)\|',l))
        if ms:
            first=ms[0]
            if l[:first.start()].strip()=='':
                start=(int(first.group(1)),int(first.group(2)))
            last=ms[-1]
            cur=(int(last.group(1)),int(last.group(2)))
            if l[last.end():].strip()!='':
                cur=(cur[0],cur[1]+1)
        elif cur and l.strip()!='':
            cur=(cur[0],cur[1]+1)
        elif l.strip()=='':
            pass
    if a<=i<=b:
        if inline:
            tag=f'{start[0]}.{start[1]:02d}' if start else ''
        else:
            mm=re.match(r'^(AA \S+ \d+:\S+) \|',l); tag=mm.group(1) if mm else ''
        print(f'{i} [{tag}] {l}')
