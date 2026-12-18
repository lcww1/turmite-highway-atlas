# LLLRRRLLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3c95a55480a86ed983eb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRLRRR](../../images/LLLRRRLLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,685 |
| Position and incoming heading | 10,686 |
| Full read/write event | 10,689 |
| Least period | 466 |
| Displacement (east, north) | (+5, -5) |

**Previously reported.** Volunteer 7,480 is the literal spelling. All three dated maps assign it to highway 513. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7480&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7481) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L271)

**Drawing and traversal.** 112 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 15,378 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRLRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLRRR/highway`, `LLLRRRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLRRR 466 5 -5 10689
```
<!-- /claim-evidence -->
