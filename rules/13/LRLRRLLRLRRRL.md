# LRLRRLLRLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLRLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/99d7e690ade6ddd64324.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLLRLRRRL](../../images/LRLRRLLRLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,789,721 |
| Position and incoming heading | 8,789,722 |
| Full read/write event | 8,789,796 |
| Least period | 172 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 4,453 is the whole-word mirror. All three dated maps assign it to highway 358. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4453&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4454) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L143)

**Drawing and traversal.** 47 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 8,806,572 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLLRLRRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLRLRRRL/highway`, `LRLRRLLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLRLRRRL 172 -2 -2 8789796
```
<!-- /claim-evidence -->
