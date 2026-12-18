# LLLLRLLLRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1cf8bbc16feab5493dda.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLRLRLR](../../images/LLLLRLLLRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,821,464 |
| Position and incoming heading | 1,821,465 |
| Full read/write event | 1,821,516 |
| Least period | 220 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 5,392 is the literal spelling. All three dated maps assign it to highway 406. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5392&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5393) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L199)

**Drawing and traversal.** 42 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 2,027,740 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLRLRLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLRLR/highway`, `LLLLRLLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLRLR 220 2 -2 1821516
```
<!-- /claim-evidence -->
