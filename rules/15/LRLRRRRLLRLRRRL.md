# LRLRRRRLLRLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLLRLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/45efe13cfbef6b54944c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLLRLRRRL](../../images/LRLRRRRLLRLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,239 |
| Position and incoming heading | 1,240 |
| Full read/write event | 1,396 |
| Least period | 220 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 17,797 is the whole-word mirror. All three dated maps assign it to highway 1044. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=17797&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L17798) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L739)

**Drawing and traversal.** 44 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,980 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLLRLRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLLRLRRRL/highway`, `LRLRRRRLLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLLRLRRRL 220 2 2 1396
```
<!-- /claim-evidence -->
