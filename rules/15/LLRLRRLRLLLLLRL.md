# LLRLRRLRLLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7dea26dbcfa60db366f8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLLLRL](../../images/LLRLRRLRLLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 750,980 |
| Position and incoming heading | 750,981 |
| Full read/write event | 751,309 |
| Least period | 2,424 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 24,395 is the whole-word mirror. All three dated maps assign it to highway 1327. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24395&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L24396) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1153)

**Drawing and traversal.** 209 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,243,512 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLLLRL/highway`, `LLRLRRLRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLLLRL 2424 -6 -6 751309
```
<!-- /claim-evidence -->
