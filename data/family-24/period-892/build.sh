#!/bin/sh
# Run in a fresh scratch copy of TurmiteLean at the revision in PERIOD892.md.
set -eu
add=$(cd "$(dirname "$0")" && pwd)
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
        *) from="$add" ;;
    esac
    cp "$from/$mod.lean" .
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
cp "$add/proof892.py" "$add/ranks12.py" "$add/clocks.py" .
python3 -B proof892.py "$jobs" "$add/fixed12.csv" "$add/extras.csv" "$add/extend.csv" "$add/chain.csv"
python3 -B "$add/all892.py" "$add"
python3 -B clocks.py
python3 -B "$add/cutoff.py"
python3 -B "$add/shared.py" "$add"
for mod in FreeRanks Indexed Square LeftRun
do
    cp "$add/$mod.lean" .
done
for file in FreeRanks.lean Indexed.lean Read[LR]*.lean Square.lean LeftRun.lean Cutoff.lean Shared.lean All892.lean
do
    mod=${file%.lean}
    LEAN_PATH="$lp" "$compiler" -s 262144 "$file" -o "$mod.olean" >"$mod.log" 2>&1
done
while read -r mod
do
    cmp "$mod.lean" "$add/$mod.lean"
done <"$add/modules.txt"
python3 -B recheck.py "$add/modules.txt" "$jobs"
