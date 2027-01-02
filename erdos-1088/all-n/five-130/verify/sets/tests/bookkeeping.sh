#!/bin/bash
# bookkeeping.sh WORK LOGS SET: report.py must accept the logs of a closed set and must reject them after each of these changes: a unit, a sector or an end is missing or open, an open cell is not listed, the model was changed, the count is missing or too large
D=$(cd "$(dirname "$0")/../src" && pwd); W=$1/bk; L=$2; s=$3; bad=0; export PYTHONDONTWRITEBYTECODE=1
chk(){ python3 $D/report.py check $W $s > $W/out; }
fresh(){ rm -rf $W; mkdir -p $W; cp $L/*.$s $L/*.$s.cells $W/; }
fresh; chk || { echo "FAIL: real logs rejected: $(cat $W/out)"; exit 1; }
t(){ fresh; python3 - "$W/$2.$s" "$3" "$4" <<'P' || { echo "FAIL: no such line for: $1"; bad=1; return; }
import sys,re
f,a,b=sys.argv[1:];L=open(f).read().split('\n');i=[k for k,l in enumerate(L) if re.search(a,l)]
if not i:sys.exit(1)
k=i[len(i)//2]
if b=='DELETE':del L[k]
else:L[k]=re.sub(a,b,L[k],count=1)
open(f,'w').write('\n'.join(L))
P
  if chk; then echo "NOT CAUGHT: $1"; bad=1; else echo "caught: $1: $(sed 's/.*OPEN: //' $W/out | cut -c1-90)"; fi; }
t "square of step N missing" N '^U ' DELETE
t "square with an open cell that is not listed" N 'left 0' 'left 1'
t "sector of a chart missing" L ' closed ' DELETE
t "sector of a chart open" L ' closed ' ' open '
t "end of a circle missing" E 'circle.*closed' DELETE
t "end of a circle open" E '(circle.* )(closed|end3)' '\1open'
t "cap of the far points lowered" M '"far": [0-9]+' '"far": 1'
t "count missing" X '^ELIM A' 'ELIM B'
t "count too large" X '^(ELIM A.*) = [0-9]+$' '\1 = 130'
t "state of step S missing" S '^A ' 'B '
exit $bad
