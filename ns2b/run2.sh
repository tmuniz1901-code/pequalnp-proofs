#!/bin/bash
# NS2-SCAN extension of the census to n = 15, 16 (reuses ../ns2/lv/L13.bin, T14.bin).
#   R14 = R(children of L13)
#   C15 = C(children of R14)          (contains every 4-vertex-critical graph on 15 vertices)
#   T15 = C15 u ext(T14)              (every non-3-colourable graph on 15 vertices)
cd "$(dirname "$0")"
G=./gen.exe
par() { # par <n> <in> <outprefix> <filter> <shards> <jobs>
  local S=$5 J=$6
  seq 0 $((S-1)) | xargs -P $J -I{} sh -c "$G ext $1 $2 $3.part{} $4 {} $S > $3.log{}"
  cat $3.log* | awk '{for(i=1;i<=NF;i++){split($i,a,"=");if(a[1]=="tested")t+=a[2];if(a[1]=="kept")k+=a[2]}} END{print "tested",t,"kept",k}'
  $G merge $3.bin $3.part*; rm -f $3.part* $3.log*
}
t() { date -u +%H:%M:%SZ; }
echo "R14 $(t)"; [ -f lv/R14.bin ] || par 13 lv/L13.bin lv/R14 R 48 12
echo "C15 $(t)"; [ -f lv/C15.bin ] || par 14 lv/R14.bin lv/C15 C 12 12
echo "X15 $(t)"; [ -f lv/X15.bin ] || par 14 lv/T14.bin lv/X15 T 1 1
$G merge lv/T15.bin lv/C15.bin lv/X15.bin
$G dump 15 lv/T15.bin > lv/T15.txt; $G dump 15 lv/C15.bin > lv/C15.txt
echo "T15 $(wc -l < lv/T15.txt) C15 $(wc -l < lv/C15.txt) $(t)"
# n = 16: run3.sh (Q14, then the two-level D search, so the ~10^8 R15 graphs are never stored)
