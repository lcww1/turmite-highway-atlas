# LLRRRLRRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/bc63f60b3d9da020cc3b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRLLLRL](../../images/LLRRRLRRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 616,796 |
| Position and incoming heading | 616,797 |
| Full read/write event | 616,797 |
| Least period | 660 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 5,923 is the whole-word mirror. All three dated maps assign it to highway 435. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5923&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5924) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L278)

**Drawing and traversal.** 113 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 789,140 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRLLLRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLLRL/highway`, `LLRRRLRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLLRL 660 6 -6 616797
```
<!-- /claim-evidence -->
