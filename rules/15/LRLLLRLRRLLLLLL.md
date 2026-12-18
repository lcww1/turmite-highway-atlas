# LRLLLRLRRLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRRLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a04d6e658d5bd9abcfaa.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRLRRLLLLLL](../../images/LRLLLRLRRLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 76,321,696 |
| Position and incoming heading | 76,321,697 |
| Full read/write event | 76,321,698 |
| Least period | 912 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 32,349 is the whole-word mirror. All three dated maps assign it to highway 1679. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32349&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L32350) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1099)

**Drawing and traversal.** 230 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 76,424,080 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLLRLRRLLLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRRLLLLLL/highway`, `LRLLLRLRRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRRLLLLLL 912 6 -6 76321698
```
<!-- /claim-evidence -->
