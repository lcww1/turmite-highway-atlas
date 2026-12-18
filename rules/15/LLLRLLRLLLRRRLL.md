# LLLRLLRLLLRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0bc51169bb65e9c93466.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLLRRRLL](../../images/LLLRLLRLLLRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 78,476,491 |
| Position and incoming heading | 78,476,492 |
| Full read/write event | 78,476,493 |
| Least period | 420 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 25,527 is the whole-word mirror. All three dated maps assign it to highway 1386. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25527&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25528) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1001)

**Drawing and traversal.** 80 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 78,705,060 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLLRRRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLRRRLL/highway`, `LLLRLLRLLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLRRRLL 420 2 2 78476493
```
<!-- /claim-evidence -->
