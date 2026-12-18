# LLLLRLLLLLRLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLLLRLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c36d0a3dfa2dd46c04bb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLLLRLRRRR](../../images/LLLLRLLLLLRLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,372,832 |
| Position and incoming heading | 9,372,833 |
| Full read/write event | 9,372,833 |
| Least period | 7,076 |
| Displacement (east, north) | (-18, +18) |

**Previously reported.** Volunteer 62,480 is the literal spelling. All three dated maps assign it to highway 2661. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62480&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L62481) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2208)

**Drawing and traversal.** 423 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 9,768,805 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLLLRLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLLLRLRRRR/highway`, `LLLLRLLLLLRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLLLRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLLLRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLLLRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLLLRLRRRR 7076 -18 18 9372833
```
<!-- /claim-evidence -->
