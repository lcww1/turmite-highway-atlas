# LLLLLLRLLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a47b63448bbfed4cf5e3.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRLLLLLRL](../../images/LLLLLLRLLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 72,259,843 |
| Position and incoming heading | 72,259,844 |
| Full read/write event | 72,259,844 |
| Least period | 554 |
| Displacement (east, north) | (-3, +3) |

**Previously reported.** Volunteer 12,223 is the whole-word mirror. All three dated maps assign it to highway 799. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12223&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12224) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L552)

**Drawing and traversal.** 66 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 72,425,280 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRLLLLLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLLLLRL/highway`, `LLLLLLRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLLLLRL 554 -3 3 72259844
```
<!-- /claim-evidence -->
