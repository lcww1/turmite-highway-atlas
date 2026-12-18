# LLRRRLRLLRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0db0778e4a579a1cd89e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRRLLR](../../images/LLRRRLRLLRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,603 |
| Position and incoming heading | 6,604 |
| Full read/write event | 6,604 |
| Least period | 386 |
| Displacement (east, north) | (-7, -7) |

**Previously reported.** Volunteer 9,820 is the literal spelling. All three dated maps assign it to highway 649. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9820&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9821) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L519)

**Drawing and traversal.** 107 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 12,738 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRRLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRRLLR/highway`, `LLRRRLRLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRRLLR 386 -7 -7 6604
```
<!-- /claim-evidence -->
