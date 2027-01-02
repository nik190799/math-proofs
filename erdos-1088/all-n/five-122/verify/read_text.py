# the 16 patterns, read from the table in five-122.md (used by the second programs)
import os,re
T=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','five-122.md')
PAT={}
for l in open(T,encoding='utf8'):
    m=re.match(r'\| (\d+) \| ([0-9= ]+) \|',l)
    if m: PAT[int(m[1])]=[tuple((int(x[0]),int(x[1])) for x in w.split('=')) for w in m[2].split()]
assert len(PAT)==16
