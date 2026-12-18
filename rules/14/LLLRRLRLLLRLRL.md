# LLLRRLRLLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ad8cf45dd39b287b7315.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRLLLRLRL](../../images/LLLRRLRLLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,120 |
| Position and incoming heading | 3,121 |
| Full read/write event | 3,121 |
| Least period | 202 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 11,175 is the whole-word mirror. All three dated maps assign it to highway 724. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11175&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11176) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L355)

**Drawing and traversal.** 48 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 3,434 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRLLLRLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLLRLRL/highway`, `LLLRRLRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLLRLRL 202 3 3 3121
```
<!-- /claim-evidence -->
