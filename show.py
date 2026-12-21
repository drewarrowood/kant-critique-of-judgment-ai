#!/usr/bin/env python3
"""show.py file start end : print lines with AA locator (inline markers carried)."""
import sys,re
SRC='/workspace/kant-seed/sources/'
f,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
lines=open(SRC+f,encoding='utf-8').read().split('\n')
inline = f.endswith('pg49543.txt')
cur=''
for i,l in enumerate(lines,1):
    if inline:
        ms=re.findall(r'\|(\d+)\.(\d+)\|',l)
    if a<=i<=b:
        aa=re.match(r'^(AA \S+ \d+:\S+) \|',l)
        tag = aa.group(1) if aa else ''
        print(f'{i} {tag} {l}')
