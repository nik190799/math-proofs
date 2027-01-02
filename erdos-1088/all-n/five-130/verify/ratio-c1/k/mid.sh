#!/bin/bash
# mid.sh BIN GOAL (in the work folder): |x|,|h| <= 4 off the discs of radius .1 about 0,+-1
# every run of sweep must end with exit code 0 and a line KE with at least one box and without a time limit; otherwise the part is open
B=$1/sweep; O=.; export TL=${TL:-600} CQL=3000 ONLY=1; S="$2 .1 .0002 4 .1"; rm -f [ABCDE]*.out runs.txt bad.txt
sw(){ "$B" "$@" > sw.txt 2>&1; e=$?; cat sw.txt; grep -q "^KE .*: boxes [1-9][0-9]* left [0-9]* time [0-9.]* \(closed\|OPEN\)$" sw.txt && [ $e = 0 ] || echo "bad run (exit $e): $*" | tee -a bad.txt; echo x >> runs.txt; }
sw 0 0 0 0 1 0 4 0 4 .01 $S A.out stA.txt
sw 1 0 0 0 1 .097 4 0 10 .01 $S B1.out stB.txt; sw 2 0 0 0 1 .097 4 0 .1 .02 $S B2.out stB.txt
sw 1 0 0 .5 1 0 4 -10 10 .01 $S B3.out stB.txt; sw 2 0 0 .5 1 0 4 0 .1 .02 $S B4.out stB.txt; sw 2 0 0 .5 -1 0 4 0 .1 .02 $S B5.out stB.txt
export LIVE=live.txt; i=0
while read a b; do i=$((i+1)); u=-8; l=-1; [ $a = 0 ] && u=0 && l=0
 sw 5 0 $a $b 1 $u 8 -8 8 .01 $S C$i.5.out; sw 6 0 $a $b 1 -1 1 0 .125 .01 $S C$i.1.out; [ $a = 0 ] || sw 6 0 $a $b 2 -1 1 0 .125 .01 $S C$i.2.out
 for g in 3 4; do sw 6 0 $a $b $g $l 1 0 .125 .01 $S C$i.$g.out; done; done < corners.txt
# second pass for the corner (.5,.866): what was left there must lie within .0005 of it. So every point of K near the corner lies in a box that was left. Cap 6 for the points of K in the two discs of radius .0006 about (.5,+-.866):
# if one of them lies in a box of C7.5, E7.5.out (OWN) bounds their number by 6. If not, all lie in boxes of C7.3, C7.4; these must have |p|, s/eps <= .0005, eps <= .0001, and the text (Section 5) shows that the cap 6 of Lemma 8 holds
awk -v a=.5 -v b=.86602540378443864676 '{x=$10-a;X=$11-a;h=$12-b;H=$13-b; if(x<0)x=-x;if(X<0)X=-X;if(h<0)h=-h;if(H<0)H=-H;if(X>x)x=X;if(H>h)h=H;r=sqrt(x*x+h*h);n++;if(r>.0005)bad++}END{print "corner 7: left boxes",n+0,"outside the patch",bad+0}' C7.*.out | tee c7.txt
cat C7.3.out C7.4.out | awk '{n++;if($1<-.0005||$2>.0005||$3<0||$4>.0005||$6>.0001)bad++}END{print "corner 7: boxes on the vertical line",n+0,"others",bad+0}' | tee -a c7.txt
redo(){ for g in $2; do ch=6; gg=$g; [ $g = 5 ] && ch=5 && gg=1; [ -s C7.$g.out ] && REDO=C7.$g.out sw $ch 0 .5 .86602540378443864676 $gg -8 8 -8 8 .01 $S $1.$g.out; done; }
env -u LIVE OWN=.0006 bash -c "$(declare -f redo sw); B=$B; S='$S'; redo E7 5" | tee e7.txt
echo "P 3 .5 .86602540378443864676 .0005" > live2.txt; export LIVE=live2.txt CQL=100000
awk '{if($2>.8660&&$2<.8661&&$1!=0){$3=.0006;$4=6;$6=.0006}print}' caps.txt > caps2.txt; OWNC=6 CPF=caps2.txt redo D7 "5 3 4"
bad=0; grep -q "outside the patch 0" c7.txt && grep -q "others 0" c7.txt && [ ! -s C7.1.out ] && [ ! -s C7.2.out ] || bad=1; awk '/^OWN/{n++;if($(NF-5)>6)b=1}END{exit b||!n}' e7.txt || bad=1; for f in A.out B?.out C[1-6].*.out D7.*.out; do [ -e $f ] && [ -s $f ] && { echo "OPEN $f"; bad=1; }; done
[ $(ls A.out B?.out C*.out | wc -l) = 38 ] || { echo "files missing"; bad=1; }
[ -s bad.txt ] && bad=1; n=$(cat runs.txt 2>/dev/null | wc -l); [ $n -ge 38 ] || { echo "runs of sweep: $n, at least 38 expected"; bad=1; }
[ $bad = 0 ] && echo "RESULT closed" || echo "RESULT OPEN"
