#!/bin/sh
# Run in a fresh scratch copy of TurmiteLean at the revision in PERIOD1212.md.
set -eu
add=$(cd "$(dirname "$0")" && pwd)
old="$add/../period-892"
base=$(cd "$add/.." && pwd)
jobs=${1:-4}
lib="$base/realisation"
seven="$base/period-492"
eight="$base/period-572"
nine="$base/period-652"
src="$base/period-732"
cp "$base/Orders.lean" "$base/Geometry.lean" "$base/multiplicity/Multiplicity.lean" TurmiteLean/
for mod in CarrierMachine CarrierParts CarrierSound CarrierLift CarrierJoin FreeTurn FirstLetter Reachability Balance Completion
do
    cp "$lib/$mod.lean" TurmiteLean/
done
lake build TurmiteLean.CarrierJoin TurmiteLean.Completion TurmiteLean.FirstLetter
cp "$lib/parts.py" "$lib/small.py" "$lib/compact.py" .
cp "$base/period-412/Readout.lean" .
cp "$seven/Diversity.lean" "$seven/Itinerary.lean" "$seven/ClockBound.lean" .
cp "$src/proof492.py" "$src/recheck.py" .
for mod in Peel Rays Door OneGate Stencil Mass
do
    cp "$eight/$mod.lean" .
done
for mod in Boundary Load Match Inventory Supply Lock Conservation
do
    cp "$nine/$mod.lean" .
done
lp="$(lake env printenv LEAN_PATH):$PWD"
compiler="$(lake env which lean)"
for mod in Readout Diversity Itinerary ClockBound Peel Rays Door OneGate Stencil Mass Boundary Load Match Inventory Supply Lock Conservation
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
for mod in Collar Limits GateEast Frontier CheckPrefix
do
    case "$mod" in
        Collar|Limits) from="$src" ;;
        GateEast|Frontier) from="$base/central-732" ;;
        *) from="$old" ;;
    esac
    cp "$from/$mod.lean" .
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
for mod in Order265 Carry13x265 Carry14x265 Shared
do
 cp "$old/$mod.lean" .
 LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
for mod in Branch1 Shared15x265 Short Four
do
    cp "$base/period-972/$mod.lean" .
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
for mod in Case180x1 Case181x1 Case181x2 Top180 Top181 Twin Shield
do
    cp "$base/period-1052/$mod.lean" .
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
prev="$base/period-1132"
for mod in ExtendA ExtendB1 ExtendC ExtendC1 ExtendC2 ExtendC3 ExtendC4 ExtendC5 Swap SixA SixB1 SixC SixC1 SixC2 SixC3 SixC4 SixC5
do
    cp "$prev/$mod.lean" .
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
cp "$add/proof1212.py" "$add/Exchange.lean" .
export PYTHONPATH="$PWD:$lib"
python3 -B proof1212.py "$jobs" "$add/fixed16.csv" "$add/seventh.csv" "$add/minimum.csv"
python3 -B "$add/all1212.py" "$add"
python3 -B "$add/shortA.py" "$add"
python3 -B "$add/chain18.py" "$add"
python3 -B "$add/written.py" "$add"
python3 -B "$add/pairproof.py" "$add"
for mod in Exchange TwoWalks $(grep '^SixMin' "$add/modules.txt") $(grep '^Seven' "$add/modules.txt") WrittenCx1 All1212
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
while read -r mod
do
    cmp "$mod.lean" "$add/$mod.lean"
done <"$add/modules.txt"
python3 -B recheck.py "$add/modules.txt" "$jobs"
