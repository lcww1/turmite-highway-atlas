# LLRLRRLLLLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/54f973cf2293d48bfa47.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLLLRR](../../images/LLRLRRLLLLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 365,042 |
| Position and incoming heading | 365,043 |
| Full read/write event | 365,321 |
| Least period | 552 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 12,340 is the literal spelling. All three dated maps assign it to highway 782. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12340&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12341) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L550)

**Drawing and traversal.** 148 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 565,800 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLLLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLLLRR/highway`, `LLRLRRLLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLLLRR 552 2 2 365321
```
<!-- /claim-evidence -->
