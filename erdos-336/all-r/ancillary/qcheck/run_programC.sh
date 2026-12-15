#!/bin/bash
# usage: run_programC.sh r n [realfile]   (run in a folder holding the programC binary and a subfolder out/)
timeout ${TL:-600} ./programC $1 $2 0 0 $3 > out/p$1_$2.txt 2> /dev/null
