# LLLLRLLRLLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRLLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b787d6d9eeb9416dd6a0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLRLLLRRLRL](../../images/LLLLRLLRLLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,431,317 |
| Position and incoming heading | 1,431,318 |
| Full read/write event | 1,431,320 |
| Least period | 270 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 42,863 is the whole-word mirror. All three dated maps assign it to highway 2052. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42863&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42864) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1626)

**Drawing and traversal.** 51 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,566,990 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLRLLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRLLLRRLRL/highway`, `LLLLRLLRLLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRLLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRLLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRLLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRLLLRRLRL 270 3 3 1431320
```
<!-- /claim-evidence -->
