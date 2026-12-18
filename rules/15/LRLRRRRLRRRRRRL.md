# LRLRRRRLRRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/57980272f359fcf67dee.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRRRRRRL](../../images/LRLRRRRLRRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,428,770 |
| Position and incoming heading | 19,428,771 |
| Full read/write event | 19,428,775 |
| Least period | 356 |
| Displacement (east, north) | (+0, +4) |

**Previously reported.** Volunteer 16,517 is the whole-word mirror. All three dated maps assign it to highway 990. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16517&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16518) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L968)

**Drawing and traversal.** 71 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 19,503,460 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRRRRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRRRRL/highway`, `LRLRRRRLRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRRRRL 356 0 4 19428775
```
<!-- /claim-evidence -->
