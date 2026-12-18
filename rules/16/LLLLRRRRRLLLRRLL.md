# LLLLRRRRRLLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRRLLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5e8bcc88cd2432ed337c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRRRRLLLRRLL](../../images/LLLLRRRRRLLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 68,679,451 |
| Position and incoming heading | 68,679,452 |
| Full read/write event | 68,679,459 |
| Least period | 2,876 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 52,751 is the whole-word mirror. All three dated maps assign it to highway 2357. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=52751&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L52752) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2178)

**Drawing and traversal.** 136 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 69,210,894 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRRRRLLLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRRLLLRRLL/highway`, `LLLLRRRRRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRRLLLRRLL 2876 6 6 68679459
```
<!-- /claim-evidence -->
