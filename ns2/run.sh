#!/bin/bash
# NS2-SCAN census driver. Levels (all up to isomorphism, connected, triangle-free, max degree <= 4):
#   L_k  every such graph on k vertices (k <= 12)
#   R_k  those with min degree >= 2, at most 4 vertices of degree 2, 3-colourable (k <= 13)
#   C_k  children of R_{k-1} with min degree >= 3, not 3-colourable (contains every 4-vertex-critical one)
#   T_k  every non-3-colourable one on k vertices = C_k  u  (one-vertex extensions of T_{k-1})
# Completeness: a non-3-colourable G either is 4-vertex-critical (2-connected, min degree >= 3, and
# G - v in R_{k-1} for v of least degree) or has a non-cut vertex v outside a critical induced
# subgraph, so G - v is in T_{k-1}.
cd "$(dirname "$0")"
G=./gen.exe
P=12
par() { # par <n> <in> <outprefix> <filter>
  for i in $(seq 0 $((P-1))); do $G ext $1 $2 $3.part$i $4 $i $P > $3.log$i & done; wait
  cat $3.log* | awk '{for(i=1;i<=NF;i++){split($i,a,"=");if(a[1]=="tested")t+=a[2];if(a[1]=="kept")k+=a[2]}} END{print "tested",t,"kept",k}'
  $G merge $3.bin $3.part*; rm -f $3.part* $3.log*
}
mkdir -p lv
[ -f lv/L2.bin ] || $G ext 1 - lv/L2.bin L 0 1
for n in $(seq 2 11); do
  [ -f lv/L$((n+1)).bin ] || { echo "L$((n+1))"; par $n lv/L$n.bin lv/L$((n+1)) L; }
done
for n in $(seq 2 12); do
  [ -f lv/R$((n+1)).bin ] || { echo "R$((n+1))"; par $n lv/L$n.bin lv/R$((n+1)) R; }
done
: > lv/T3.bin
for n in $(seq 3 13); do
  echo "C$((n+1))"; par $n lv/R$n.bin lv/C$((n+1)) C
  echo "X$((n+1))"; par $n lv/T$n.bin lv/X$((n+1)) T
  $G merge lv/T$((n+1)).bin lv/C$((n+1)).bin lv/X$((n+1)).bin
done
for n in $(seq 4 14); do $G dump $n lv/T$n.bin > lv/T$n.txt; echo "T$n $(wc -l < lv/T$n.txt)"; done
