# LLRRRLRLLLRLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLRLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a2077784f353fc237425.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLLRLLRRL](../../images/LLRRRLRLLLRLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 193,417 |
| Position and incoming heading | 193,418 |
| Full read/write event | 193,422 |
| Least period | 1,702 |
| Displacement (east, north) | (-15, +15) |

**Previously reported.** Volunteer 39,843 is the whole-word mirror. All three dated maps assign it to highway 1956. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=39843&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L39844) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2154)

**Drawing and traversal.** 350 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 219,558 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLLRLLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLRLLRRL/highway`, `LLRRRLRLLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLRLLRRL 1702 -15 15 193422
```
<!-- /claim-evidence -->
