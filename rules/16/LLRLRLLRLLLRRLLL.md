# LLRLRLLRLLLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b60210bf9ed43662f43b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRLLLRRLLL](../../images/LLRLRLLRLLLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 25,399,691 |
| Position and incoming heading | 25,399,692 |
| Full read/write event | 25,399,834 |
| Least period | 308 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 59,243 is the whole-word mirror. All three dated maps assign it to highway 2564. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=59243&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L59244) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1728)

**Drawing and traversal.** 81 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 25,547,060 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRLLLRRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLLRRLLL/highway`, `LLRLRLLRLLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLLRRLLL 308 -2 2 25399834
```
<!-- /claim-evidence -->
