# LLLLLRRLLLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/45b076b8751942247e82.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRLLLLRLLL](../../images/LLLLLRRLLLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 64,754,393 |
| Position and incoming heading | 64,754,394 |
| Full read/write event | 64,754,394 |
| Least period | 30,584 |
| Displacement (east, north) | (+30, -30) |

**Previously reported.** Volunteer 30,623 is the whole-word mirror. All three dated maps assign it to highway 1607. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30623&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30624) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1171)

**Drawing and traversal.** 2,224 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 64,987,960 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRLLLLRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLLLRLLL/highway`, `LLLLLRRLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLLLRLLL 30584 30 -30 64754394
```
<!-- /claim-evidence -->
