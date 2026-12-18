# LLLLRLLLLLRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLLLRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a8d5e5185f28efba0207.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLLLRLLRL](../../images/LLLLRLLLLLRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 27,152,458 |
| Position and incoming heading | 27,152,459 |
| Full read/write event | 27,152,460 |
| Least period | 1,280 |
| Displacement (east, north) | (+4, -8) |

**Previously reported.** Volunteer 23,535 is the whole-word mirror. All three dated maps assign it to highway 1288. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23535&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23536) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1127)

**Drawing and traversal.** 202 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 27,198,720 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLLLRLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLLLRLLRL/highway`, `LLLLRLLLLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLLLRLLRL 1280 4 -8 27152460
```
<!-- /claim-evidence -->
