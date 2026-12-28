#!/bin/bash
# replay_test.sh OUT [OLD NEW]: builds replay.cpp with the search program, optionally with the text OLD replaced by NEW (planted error).
# Run: VC=0 OUT SEED SECONDS < positions.txt.  (VC=0: without the rules VECTOR and PLACES.  The sets of positions.txt obey the rules for pairs of further points only: some have
# three further points and a base point with six different distances, or do not satisfy (H1), and those two rules rightly exclude them.)  Wanted: "WRONGLY CLOSED 0"; with a planted error it should not be 0.
D=$(cd "$(dirname "$0")" && pwd)
python3 -I - "$D/../edge_search.cpp" "$1.cpp" "$2" "$3" <<'P' || exit 9
import sys
t = open(sys.argv[1]).read()
if sys.argv[3]: assert t.count(sys.argv[3]) == 1; t = t.replace(sys.argv[3], sys.argv[4])
open(sys.argv[2], 'w').write(t)
P
g++ -fpermissive -O2 -march=native -w -DSRC="\"$1.cpp\"" -o "$1" "$D/replay.cpp"
