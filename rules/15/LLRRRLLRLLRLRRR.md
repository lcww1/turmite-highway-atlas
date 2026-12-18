# LLRRRLLRLLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f0d649661cec69f47794.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLRLRRR](../../images/LLRRRLLRLLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,524,650 |
| Position and incoming heading | 6,524,651 |
| Full read/write event | 6,524,928 |
| Least period | 288 |
| Displacement (east, north) | (+0, -4) |

**Previously reported.** Volunteer 29,852 is the literal spelling. All three dated maps assign it to highway 1562. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29852&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L29853) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L901)

**Drawing and traversal.** 15 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 6,635,808 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLRLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLRLRRR/highway`, `LLRRRLLRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLRLRRR 288 0 -4 6524928
```
<!-- /claim-evidence -->
