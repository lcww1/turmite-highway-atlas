# LLLLRLRLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a2150e8be61640df3cd3.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLRLLLRRR](../../images/LLLLRLRLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 47,702 |
| Position and incoming heading | 47,703 |
| Full read/write event | 47,782 |
| Least period | 116 |
| Displacement (east, north) | (+0, -2) |

**Previously reported.** Volunteer 7,248 is the literal spelling. All three dated maps assign it to highway 502. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7248&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7249) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L84)

**Drawing and traversal.** 16 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 59,508 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLRLLLRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLLLRRR/highway`, `LLLLRLRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLLLRRR 116 0 -2 47782
```
<!-- /claim-evidence -->
