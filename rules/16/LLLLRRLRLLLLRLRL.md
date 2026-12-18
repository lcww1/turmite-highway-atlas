# LLLLRRLRLLLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRLLLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c872525b558d579dcaca.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRLRLLLLRLRL](../../images/LLLLRRLRLLLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 91,111,830 |
| Position and incoming heading | 91,111,831 |
| Full read/write event | 91,111,837 |
| Least period | 1,320 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 44,879 is the whole-word mirror. All three dated maps assign it to highway 2119. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=44879&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L44880) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2132)

**Drawing and traversal.** 187 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 91,239,720 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRLRLLLLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRLLLLRLRL/highway`, `LLLLRRLRLLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRLLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRLLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRLLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRLLLLRLRL 1320 6 6 91111837
```
<!-- /claim-evidence -->
