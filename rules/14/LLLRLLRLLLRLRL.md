# LLLRLLRLLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7553a4829ba7988f4dea.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLLRLRL](../../images/LLLRLLRLLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 44,691,508 |
| Position and incoming heading | 44,691,509 |
| Full read/write event | 44,691,713 |
| Least period | 288 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 11,191 is the whole-word mirror. All three dated maps assign it to highway 736. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11191&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11192) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L467)

**Drawing and traversal.** 48 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 44,826,912 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLLRLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLRLRL/highway`, `LLLRLLRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLRLRL 288 -2 -2 44691713
```
<!-- /claim-evidence -->
