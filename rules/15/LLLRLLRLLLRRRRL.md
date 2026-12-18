# LLLRLLRLLLRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/da7a1d908891ee3e4d30.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLLRRRRL](../../images/LLLRLLRLLLRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,899,170 |
| Position and incoming heading | 10,899,171 |
| Full read/write event | 10,899,515 |
| Least period | 412 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 17,335 is the whole-word mirror. All three dated maps assign it to highway 1030. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=17335&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L17336) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L999)

**Drawing and traversal.** 66 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 10,969,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLLRRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLRRRRL/highway`, `LLLRLLRLLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLRRRRL 412 2 2 10899515
```
<!-- /claim-evidence -->
