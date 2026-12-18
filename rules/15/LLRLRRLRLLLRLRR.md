# LLRLRRLRLLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/4b33ba5c88379c297c3d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLRLRR](../../images/LLRLRRLRLLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 17,459,401 |
| Position and incoming heading | 17,459,402 |
| Full read/write event | 17,459,402 |
| Least period | 488 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 26,804 is the literal spelling. All three dated maps assign it to highway 1438. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26804&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26805) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1030)

**Drawing and traversal.** 137 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 17,490,408 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLRLRR/highway`, `LLRLRRLRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLRLRR 488 -2 -2 17459402
```
<!-- /claim-evidence -->
