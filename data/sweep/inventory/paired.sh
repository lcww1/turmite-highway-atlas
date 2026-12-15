#!/bin/bash
# Rebuild 15- and 16-letter evidence under a fresh output root.
set -eu
atlas=$(cd "$1" && pwd)
mkdir "$2"
dest=$(cd "$2" && pwd)
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
work=$dest/work
out=$dest/out
cxx=${CXX:-c++}
python3 prepare.py "$atlas" sets "$work" "$out"
python3 rank_meta.py "$atlas" "$work"
for cmd in audit rank replay_seeds; do
  "$cxx" -std=c++17 -O3 "$cmd.cpp" -o "$work/$cmd"
done
for sheet in sixteen fifteen; do
  mkdir "$out/$sheet"
  "$work/audit" "$work/$sheet" "$out/$sheet"
  "$work/rank" "$work/$sheet" "$out/$sheet"
done
python3 join.py "$atlas" "$work" "$out"
for sheet in sixteen fifteen; do
  "$work/replay_seeds" "$work/$sheet" "$work/$sheet.witnesses" "$out/$sheet/universal.csv"
done
python3 bands.py "$atlas" "$out"
