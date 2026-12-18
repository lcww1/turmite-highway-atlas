# LLLLRLLLRRLRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRRLRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f2160c4f6c0b910c4c35.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLRRLRLRLR](../../images/LLLLRLLLRRLRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 926 |
| Position and incoming heading | 927 |
| Full read/write event | 931 |
| Least period | 840 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 43,792 is the literal spelling. All three dated maps assign it to highway 2076. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=43792&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L43793) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2061)

**Drawing and traversal.** 161 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,680 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLRRLRLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRRLRLRLR/highway`, `LLLLRLLLRRLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRRLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRRLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRRLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRRLRLRLR 840 6 6 931
```
<!-- /claim-evidence -->
