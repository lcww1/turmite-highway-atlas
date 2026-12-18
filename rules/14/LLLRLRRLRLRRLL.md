# LLLRLRRLRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/034f5f0d84c396e4205f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRLRRLL](../../images/LLLRLRRLRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 95,604,435 |
| Position and incoming heading | 95,604,436 |
| Full read/write event | 95,604,437 |
| Least period | 9,684 |
| Displacement (east, north) | (+4, -28) |

**Previously reported.** Volunteer 12,951 is the whole-word mirror. All three dated maps assign it to highway 838. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12951&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12952) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L619)

**Drawing and traversal.** 1,557 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 96,163,446 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRLRRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLRRLL/highway`, `LLLRLRRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLRRLL 9684 4 -28 95604437
```
<!-- /claim-evidence -->
