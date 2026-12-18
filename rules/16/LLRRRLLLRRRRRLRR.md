# LLRRRLLLRRRRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRRRRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0715c1869ed8d21daaf1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLRRRRRLRR](../../images/LLRRRLLLRRRRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 69,787,843 |
| Position and incoming heading | 69,787,844 |
| Full read/write event | 69,799,390 |
| Least period | 20,776 |
| Displacement (east, north) | (-42, -42) |

**Previously reported.** Volunteer 57,116 is the literal spelling. All three dated maps assign it to highway 2485. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57116&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57117) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2214)

**Drawing and traversal.** 2,444 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 70,350,440 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLRRRRRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRRRRRLRR/highway`, `LLRRRLLLRRRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRRRRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRRRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRRRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRRRRRLRR 20776 -42 -42 69799390
```
<!-- /claim-evidence -->
