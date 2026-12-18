# LRLRLRRLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3c75a14f276a6dac85cd.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRRR](../../images/LRLRLRRLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 423,901 |
| Position and incoming heading | 423,902 |
| Full read/write event | 423,903 |
| Least period | 544 |
| Displacement (east, north) | (+8, +0) |

**Previously reported.** Volunteer 7,274 is the literal spelling. All three dated maps assign it to highway 505. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7274&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7275) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L273)

**Drawing and traversal.** 160 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 557,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRRR/highway`, `LRLRLRRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRRR 544 8 0 423903
```
<!-- /claim-evidence -->
