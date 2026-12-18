# LLRRRLRRRRLRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRRRLRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a35726ff62433b77394c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRRRLRRRLR](../../images/LLRRRLRRRRLRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,898 |
| Position and incoming heading | 6,899 |
| Full read/write event | 6,899 |
| Least period | 1,816 |
| Displacement (east, north) | (+10, +10) |

**Previously reported.** Volunteer 48,092 is the literal spelling. All three dated maps assign it to highway 2212. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=48092&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L48093) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2159)

**Drawing and traversal.** 348 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 9,080 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRRRLRRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRRRLRRRLR/highway`, `LLRRRLRRRRLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRRRLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRRRLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRRRLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRRRLRRRLR 1816 10 10 6899
```
<!-- /claim-evidence -->
