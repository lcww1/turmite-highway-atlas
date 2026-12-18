# LLLRLLRRLRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/deef53a82dbe1edc7cf1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLLLRL](../../images/LLLRLLRRLRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 41,456,410 |
| Position and incoming heading | 41,456,411 |
| Full read/write event | 41,456,411 |
| Least period | 400 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 23,863 is the whole-word mirror. All three dated maps assign it to highway 1307. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23863&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23864) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L994)

**Drawing and traversal.** 90 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 41,779,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLLRL/highway`, `LLLRLLRRLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLLRL 400 -2 -2 41456411
```
<!-- /claim-evidence -->
