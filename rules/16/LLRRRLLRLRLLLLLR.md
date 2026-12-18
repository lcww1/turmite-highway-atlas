# LLRRRLLRLRLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLRLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ade27018e47bf4b2397a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLRLLLLLR](../../images/LLRRRLLRLRLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 15,580,961 |
| Position and incoming heading | 15,580,962 |
| Full read/write event | 15,581,619 |
| Least period | 758 |
| Displacement (east, north) | (+5, +5) |

**Previously reported.** Volunteer 33,436 is the literal spelling. All three dated maps assign it to highway 1713. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=33436&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L33437) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2049)

**Drawing and traversal.** 135 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 15,602,178 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLRLLLLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLRLLLLLR/highway`, `LLRRRLLRLRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLRLLLLLR 758 5 5 15581619
```
<!-- /claim-evidence -->
