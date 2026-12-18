# LRLRLRRLLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/975959ba91bf0e246ede.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRLRL](../../images/LRLRLRRLLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 618,478 |
| Position and incoming heading | 618,479 |
| Full read/write event | 618,479 |
| Least period | 1,260 |
| Displacement (east, north) | (+16, +0) |

**Previously reported.** Volunteer 11,157 is the whole-word mirror. All three dated maps assign it to highway 722. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11157&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11158) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L598)

**Drawing and traversal.** 354 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 646,380 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRLRL/highway`, `LRLRLRRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRLRL 1260 16 0 618479
```
<!-- /claim-evidence -->
