# LLLLRLRRLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/83576b41203100eb806e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLRRLLLLRRR](../../images/LLLLRLRRLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,114,537 |
| Position and incoming heading | 5,114,538 |
| Full read/write event | 5,115,332 |
| Least period | 1,948 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 28,880 is the literal spelling. All three dated maps assign it to highway 1525. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28880&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L28881) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1145)

**Drawing and traversal.** 258 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 5,653,743 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLRRLLLLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLLLLRRR/highway`, `LLLLRLRRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLLLLRRR 1948 -6 6 5115332
```
<!-- /claim-evidence -->
