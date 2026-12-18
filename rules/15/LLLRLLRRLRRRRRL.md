# LLLRLLRRLRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9c16f877e18b3e76d221.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRRRRRL](../../images/LLLRLLRRLRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,538,462 |
| Position and incoming heading | 19,538,463 |
| Full read/write event | 19,538,463 |
| Least period | 168 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 16,695 is the whole-word mirror. All three dated maps assign it to highway 134. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16695&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16696) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L485)

**Drawing and traversal.** 36 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 19,611,816 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRRRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRRRRRL/highway`, `LLLRLLRRLRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRRRRRL 168 2 -2 19538463
```
<!-- /claim-evidence -->
