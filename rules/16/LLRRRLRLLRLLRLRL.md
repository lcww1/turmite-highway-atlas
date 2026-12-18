# LLRRRLRLLRLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/41a7bdd7c8545e0004ae.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRLLRLRL](../../images/LLRRRLRLLRLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 37,803 |
| Position and incoming heading | 37,804 |
| Full read/write event | 37,813 |
| Least period | 870 |
| Displacement (east, north) | (+7, +7) |

**Previously reported.** Volunteer 44,451 is the whole-word mirror. All three dated maps assign it to highway 2098. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=44451&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L44452) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2064)

**Drawing and traversal.** 188 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 56,550 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRLLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLLRLRL/highway`, `LLRRRLRLLRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLLRLRL 870 7 7 37813
```
<!-- /claim-evidence -->
