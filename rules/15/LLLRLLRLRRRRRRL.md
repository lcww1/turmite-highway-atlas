# LLLRLLRLRRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a50d66c32dd71631e768.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRRRRRL](../../images/LLLRLLRLRRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,523,906 |
| Position and incoming heading | 5,523,907 |
| Full read/write event | 5,523,935 |
| Least period | 168 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 16,567 is the whole-word mirror. All three dated maps assign it to highway 11. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16567&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16568) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L483)

**Drawing and traversal.** 34 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 5,677,224 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRRRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRRRRRL/highway`, `LLLRLLRLRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRRRRRL 168 2 2 5523935
```
<!-- /claim-evidence -->
