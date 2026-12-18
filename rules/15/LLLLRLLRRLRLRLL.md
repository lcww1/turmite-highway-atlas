# LLLLRLLRRLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/317cd08eaa067a09b546.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLRRLRLRLL](../../images/LLLLRLLRRLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 71,997,233 |
| Position and incoming heading | 71,997,234 |
| Full read/write event | 71,997,235 |
| Least period | 2,544 |
| Displacement (east, north) | (-10, -10) |

**Previously reported.** Volunteer 27,247 is the whole-word mirror. All three dated maps assign it to highway 1471. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27247&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27248) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1154)

**Drawing and traversal.** 393 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 72,032,315 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLRRLRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRLRLRLL/highway`, `LLLLRLLRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRLRLRLL 2544 -10 -10 71997235
```
<!-- /claim-evidence -->
