#!/bin/bash
# Rebuild a finite construction using only family.csv and small local scripts.
set -eu
out=$(cd "$1" && pwd)
work=$(cd "$2" && pwd)
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 splice.py "$out" "$out/spliced" --deep
python3 joinrows.py "$out" "$work"
"${CXX:-c++}" -std=c++17 -O3 check_orders.cpp -o "$work/check_orders"
"$work/check_orders" < "$work/all-orders.txt" > "$work/orders.log"
head -3 "$work/orders.log"
gzip -n -9 -c "$work/all-orders.txt" > "$out/spliced/orders.txt.gz"
python3 check_catalogue.py "$out" "$work"
