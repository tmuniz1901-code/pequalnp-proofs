#!/bin/bash
# Independent completeness cross-check for T13, T14: extend EVERY connected triangle-free
# max-deg-4 graph on n-1 vertices (L12, then the full L13) and keep the non-3-colourable
# children (no criticality or min-degree argument used). Must give the same classes as run.sh.
cd "$(dirname "$0")"
G=./gen.exe; P=12
par() { for i in $(seq 0 $((P-1))); do $G ext $1 $2 $3.part$i $4 $i $P > $3.log$i & done; wait
  cat $3.log* | awk '{for(i=1;i<=NF;i++){split($i,a,"=");if(a[1]=="tested")t+=a[2];if(a[1]=="kept")k+=a[2]}} END{print "tested",t,"kept",k}'
  $G merge $3.bin $3.part*; rm -f $3.part* $3.log*; }
echo N12; par 11 lv/L11.bin lv/N12 N
echo N13; par 12 lv/L12.bin lv/N13 N
echo L13; [ -f lv/L13.bin ] || par 12 lv/L12.bin lv/L13 L
echo N14; par 13 lv/L13.bin lv/N14 N
for n in 12 13 14; do echo "T$n vs N$n:"; $G merge lv/U$n.bin lv/T$n.bin lv/N$n.bin; done
