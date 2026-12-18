# LLRRRLRLLLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/28770e76d29f2dd0a947.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLLLLRRRL](../../images/LLRRRLRLLLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 774,720 |
| Position and incoming heading | 774,721 |
| Full read/write event | 774,721 |
| Least period | 724 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 36,771 is the whole-word mirror. All three dated maps assign it to highway 1838. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=36771&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L36772) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2035)

**Drawing and traversal.** 76 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,483,476 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLLLLRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLLLRRRL/highway`, `LLRRRLRLLLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLLLRRRL 724 -2 -2 774721
```
<!-- /claim-evidence -->
