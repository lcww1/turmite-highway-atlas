# LLRLRLLLRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b6025ad0e43cae51ee28.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRRLLR](../../images/LLRLRLLLRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,794,548 |
| Position and incoming heading | 10,794,549 |
| Full read/write event | 10,794,574 |
| Least period | 860 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 4,884 is the literal spelling. All three dated maps assign it to highway 384. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4884&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4885) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L288)

**Drawing and traversal.** 230 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 11,008,836 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRRLLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRLLR/highway`, `LLRLRLLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRLLR 860 6 -6 10794574
```
<!-- /claim-evidence -->
