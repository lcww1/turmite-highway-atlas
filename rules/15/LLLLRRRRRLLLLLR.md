# LLLLRRRRRLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRRLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c09387ab31cb43555fa8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRRRRLLLLLR](../../images/LLLLRRRRRLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 149,792 |
| Position and incoming heading | 149,793 |
| Full read/write event | 149,793 |
| Least period | 474 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 16,880 is the literal spelling. All three dated maps assign it to highway 1010. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16880&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16881) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1027)

**Drawing and traversal.** 72 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 243,162 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRRRRLLLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRRLLLLLR/highway`, `LLLLRRRRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRRLLLLLR 474 3 3 149793
```
<!-- /claim-evidence -->
