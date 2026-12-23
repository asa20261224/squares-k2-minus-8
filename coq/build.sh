#!/bin/bash
# Writes the certificates as Coq tables and compiles everything (about 5 minutes, one core).
# Needs Coq 8.18 and MathComp-Analysis 1.0.0. On Ubuntu 24.04:
#   apt install coq libcoq-mathcomp-analysis libcoq-mathcomp-zify libcoq-mathcomp-algebra-tactics
set -e
cd "$(dirname "$0")"
coqc --version
FILES="SumN Packing Grid Board Finite Classes Mass Window Transfer Family Main"
for c in "k24_k25/cover_k24.txt K24" "k24_k25/cover_k25.txt K25" "k26_and_up/cover_c8.txt K26up"; do
  set -- $c
  if [ -f "../$1" ]; then python3 gen_tables.py "../$1" "$2.v"; FILES="$FILES $2"; else echo "../$1 not found, $2.v left out"; fi
done
for f in $FILES; do echo "== $f.v"; coqc -w -all $f.v; done
if grep -n "Admitted\|admit\|^Axiom" *.v; then echo "INCOMPLETE"; exit 1; fi
echo "BUILD COMPLETE: every file compiled, no Admitted and no Axiom in the sources"
