# LLLLRLRRLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f21e2f13f80afe7b69cb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLRRLLLRRLR](../../images/LLLLRLRRLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,612 |
| Position and incoming heading | 2,613 |
| Full read/write event | 2,704 |
| Least period | 156 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 22,736 is the literal spelling. All three dated maps assign it to highway 1254. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22736&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L22737) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L453)

**Drawing and traversal.** 31 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 5,148 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLRRLLLRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLLLRRLR/highway`, `LLLLRLRRLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLLLRRLR 156 2 2 2704
```
<!-- /claim-evidence -->
