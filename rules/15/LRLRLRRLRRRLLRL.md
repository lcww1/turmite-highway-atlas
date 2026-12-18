# LRLRLRRLRRRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRRRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3b2afb2e7120b35d5bed.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLRRRLLRL](../../images/LRLRLRRLRRRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 86,636,584 |
| Position and incoming heading | 86,636,585 |
| Full read/write event | 86,636,585 |
| Least period | 260 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 22,677 is the whole-word mirror. All three dated maps assign it to highway 1268. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22677&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L22678) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L852)

**Drawing and traversal.** 67 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 86,794,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLRRRLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRRRLLRL/highway`, `LRLRLRRLRRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRRRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRRRLLRL 260 2 -2 86636585
```
<!-- /claim-evidence -->
