#!/bin/bash
# Input source is an unmodified Git archive of the exact Atlas revision.
# Second argument MUST name a new, empty destination that does not exist.
set -eu
atlas=$(cd "$1" && pwd)
base=$(cd "$(dirname "$0")" && pwd)
case "$2" in /*) target=$2 ;; *) target=$PWD/$2 ;; esac
cd "$base"
bash paired.sh "$atlas" "$target"
dest=$(cd "$target" && pwd)
work=$dest/work
out=$dest/out
export PYTHONDONTWRITEBYTECODE=1
cxx=${CXX:-c++}
python3 diagram.py "$atlas" "$out"
mkdir "$out/extension"
"$cxx" -std=c++17 -O3 extension17.cpp -o "$work/extend"
"$work/extend" 0 "$work/U-reads.bin" "$out/extension/literal"
"$work/extend" 1 "$work/U-mirror.bin" "$out/extension/mirror"
cmp "$work/U-reads.bin" "$work/U-mirror.bin"
python3 extension_meta.py "$work" "$out/extension"
"$cxx" -std=c++17 -O3 -DDEEP audit.cpp -o "$work/audit_deep"
"$work/audit_deep" "$work/seventeen" "$out/extension"
"$cxx" -std=c++17 -O3 -DLARGE17 rank.cpp -o "$work/rank17"
"$work/rank17" "$work/seventeen" "$out/extension"
python3 targets.py "$work" "$out"
"$cxx" -std=c++17 -O3 track17.cpp -o "$work/track17"
"$work/track17" "$work" "$out/extension"
python3 shape17.py "$out"
python3 third.py "$out"
python3 expand_prepare.py "$atlas" "$work"
"$cxx" -std=c++17 -O3 expand_replay.cpp -o "$work/expand_replay"
"$work/expand_replay" < "$work/tacks.in" > "$work/tacks.labels"
python3 expand.py "$atlas" "$work" "$out"
"$work/rank" "$work/wider" "$out/wider" 2> "$work/wider.log"
python3 carriers.py "$work" "$out"
python3 export_family.py "$work" "$out"
python3 family.py "$out/family.csv" "$out/family-seeds.csv"
bash build_splices.sh "$out" "$work"
python3 explorer.py "$out"
