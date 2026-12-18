# LLRLLLRRLRLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRLRLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ee7909096ee7a3ba4ea5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRRLRLRLRRR](../../images/LLRLLLRRLRLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,099,675 |
| Position and incoming heading | 5,099,676 |
| Full read/write event | 5,099,680 |
| Least period | 356 |
| Displacement (east, north) | (+0, +4) |

**Previously reported.** Volunteer 60,100 is the literal spelling. All three dated maps assign it to highway 2587. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60100&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60101) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1815)

**Drawing and traversal.** 63 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 5,103,972 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRRLRLRLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRLRLRLRRR/highway`, `LLRLLLRRLRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRLRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRLRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRLRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRLRLRLRRR 356 0 4 5099680
```
<!-- /claim-evidence -->
