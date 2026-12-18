# LLRLRLLLLRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7a5825082ad583cbd4ed.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLLRLRLRL](../../images/LLRLRLLLLRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 14,815,146 |
| Position and incoming heading | 14,815,147 |
| Full read/write event | 14,815,147 |
| Least period | 268 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 21,995 is the whole-word mirror. All three dated maps assign it to highway 1238. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=21995&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L21996) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L874)

**Drawing and traversal.** 68 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 14,819,596 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLLRLRLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLRLRL/highway`, `LLRLRLLLLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLRLRL 268 2 2 14815147
```
<!-- /claim-evidence -->
