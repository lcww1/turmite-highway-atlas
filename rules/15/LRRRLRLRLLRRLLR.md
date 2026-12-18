# LRRRLRLRLLRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLRLLRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/95ef08155c68573af59c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRLRLLRRLLR](../../images/LRRRLRLRLLRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,394,622 |
| Position and incoming heading | 21,394,623 |
| Full read/write event | 21,394,623 |
| Least period | 136 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 19,630 is the literal spelling. All three dated maps assign it to highway 1137. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=19630&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L19631) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L380)

**Drawing and traversal.** 32 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 21,446,792 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRLRLLRRLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLRLLRRLLR/highway`, `LRRRLRLRLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLRLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRLRLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLRLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLRLLRRLLR 136 2 -2 21394623
```
<!-- /claim-evidence -->
