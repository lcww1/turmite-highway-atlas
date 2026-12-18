# LLRLLLRRLRLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRLRLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1e8c618b9ea15185d803.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRRLRLLLLRL](../../images/LLRLLLRRLRLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,889,014 |
| Position and incoming heading | 10,889,015 |
| Full read/write event | 10,889,015 |
| Least period | 1,554 |
| Displacement (east, north) | (+9, +5) |

**Previously reported.** Volunteer 48,443 is the whole-word mirror. All three dated maps assign it to highway 2231. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=48443&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L48444) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2149)

**Drawing and traversal.** 289 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 11,008,008 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRRLRLLLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRLRLLLLRL/highway`, `LLRLLLRRLRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRLRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRLRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRLRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRLRLLLLRL 1554 9 5 10889015
```
<!-- /claim-evidence -->
