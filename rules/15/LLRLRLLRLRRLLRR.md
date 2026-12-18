# LLRLRLLRLRRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/44cd629aa795c2f342d8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRLRRLLRR](../../images/LLRLRLLRLRRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 44,162,047 |
| Position and incoming heading | 44,162,048 |
| Full read/write event | 44,162,136 |
| Least period | 188 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 26,260 is the literal spelling. All three dated maps assign it to highway 560. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26260&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26261) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L584)

**Drawing and traversal.** 50 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 44,277,948 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRLRRLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRRLLRR/highway`, `LLRLRLLRLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRRLLRR 188 2 2 44162136
```
<!-- /claim-evidence -->
