#!/bin/bash
# NS2-SCAN, n = 16 (after run2.sh made T15; gen.exe = gen.c with the D filter and streamed parents):
#   Q14 = Q(children of L13), merged;  D16 = C(children of R(children of Q14)) without storing R15
#   T16 = D16 u ext(T15)
cd "$(dirname "$0")"
G=./gen.exe
t() { date -u +%H:%M:%SZ; }
if [ ! -f lv/Q14.bin ]; then
  seq 0 95 | xargs -P 8 -I{} sh -c "$G ext 13 lv/L13.bin lv/Q14.part{} Q {} 96 > lv/Q14.log{}"
  cat lv/Q14.log* | awk '{for(i=1;i<=NF;i++){split($i,a,"=");if(a[1]=="tested")t+=a[2];if(a[1]=="kept")k+=a[2]}} END{print "Q14 tested",t,"kept",k}'
  ls lv/Q14.part* | wc -l
  $G merge lv/Q14.bin lv/Q14.part* && rm -f lv/Q14.part* lv/Q14.log*
fi
echo "D16 $(t)"
S=240
seq 0 $((S-1)) | xargs -P 12 -I{} sh -c "$G ext 14 lv/Q14.bin lv/D16.part{} D {} $S > lv/D16.log{}"
cat lv/D16.log* | awk '{for(i=1;i<=NF;i++){split($i,a,"=");if(a[1]=="tested")t+=a[2];if(a[1]=="mid")m+=a[2];if(a[1]=="kept")k+=a[2]}} END{print "D16 tested",t,"R15 instances",m,"kept",k}'
ls lv/D16.log* | wc -l
$G merge lv/C16.bin lv/D16.part*
echo "X16 $(t)"
seq 0 3 | xargs -P 4 -I{} sh -c "$G ext 15 lv/T15.bin lv/X16.part{} T {} 4 > lv/X16.log{}"
$G merge lv/X16.bin lv/X16.part*
$G merge lv/T16.bin lv/C16.bin lv/X16.bin
$G dump 16 lv/T16.bin > lv/T16.txt; $G dump 16 lv/C16.bin > lv/C16.txt
echo "T16 $(wc -l < lv/T16.txt) C16 $(wc -l < lv/C16.txt) $(t)"
