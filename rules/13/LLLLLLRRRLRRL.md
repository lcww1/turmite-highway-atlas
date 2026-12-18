# LLLLLLRRRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/bfb140ec722e00add6c4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRRRLRRL](../../images/LLLLLLRRRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,084 |
| Position and incoming heading | 5,085 |
| Full read/write event | 5,477 |
| Least period | 1,644 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 4,671 is the whole-word mirror. All three dated maps assign it to highway 369. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4671&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4672) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L299)

**Drawing and traversal.** 168 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 8,220 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRRRLRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRRLRRL/highway`, `LLLLLLRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRRLRRL 1644 6 6 5477
```
<!-- /claim-evidence -->
