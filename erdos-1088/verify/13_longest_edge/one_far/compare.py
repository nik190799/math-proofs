# end of lemma34.sh: nothing may be left; and the lists are compared with the recorded ones in data/.
import sys
def rd(f):
    try: return {l for l in open(f).read().split('\n') if l}
    except FileNotFoundError: return None
left={f:len(rd(f)) for f in ('q2222','q3311','q332')}
print('patterns on 8 points left:',left)
for f in 'bad5.txt p_01201.4 p_01230120.4 p_01230120.5 p_01230120.6 p_01230123.7 z6 z7 e6 q6 e7 q7 e8'.split():
    a,b=rd(f),rd(sys.argv[1]+'/'+f); print(f'{f:15s}',len(a),'recorded',len(b),'IDENTICAL' if a==b else f'DIFFERENT: only new {len(a-b)}, only recorded {len(b-a)}')
print('(e6, z7 and the lists before them do not depend on time limits; q6, e7, q7, e8 can be longer on a slow machine, since undecided patterns are kept)')
ok=not any(left.values()); print('RESULT Lemma 34:','no pattern on 8 points left, |N| <= 7' if ok else 'NOT FINISHED'); sys.exit(0 if ok else 1)
