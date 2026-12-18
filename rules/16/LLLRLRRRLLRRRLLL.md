# LLLRLRRRLLRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRLLRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ebe75636d5583eaf788a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRRLLRRRLLL](../../images/LLLRLRRRLLRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 60,865,830 |
| Position and incoming heading | 60,865,831 |
| Full read/write event | 60,865,831 |
| Least period | 356 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 58,135 is the whole-word mirror. All three dated maps assign it to highway 2538. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58135&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L58136) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1813)

**Drawing and traversal.** 59 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 60,879,204 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRRLLRRRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRLLRRRLLL/highway`, `LLLRLRRRLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRLLRRRLLL 356 2 2 60865831
```
<!-- /claim-evidence -->
