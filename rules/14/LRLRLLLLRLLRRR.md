# LRLRLLLLRLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLLRLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7148cd0a1d042571a0bc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLLLLRLLRRR](../../images/LRLRLLLLRLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,964,049 |
| Position and incoming heading | 5,964,050 |
| Full read/write event | 5,964,074 |
| Least period | 200 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 14,602 is the literal spelling. All three dated maps assign it to highway 523. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14602&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14603) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L354)

**Drawing and traversal.** 44 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 6,144,200 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLLLLRLLRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLLRLLRRR/highway`, `LRLRLLLLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLLRLLRRR 200 2 -2 5964074
```
<!-- /claim-evidence -->
