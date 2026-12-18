# LRLRLLLRRLRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRRLRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e2c33888df39c061cfcc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLLLRRLRRRRRL](../../images/LRLRLLLRRLRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 503,910 |
| Position and incoming heading | 503,911 |
| Full read/write event | 503,911 |
| Least period | 2,196 |
| Displacement (east, north) | (+4, -12) |

**Previously reported.** Volunteer 33,397 is the whole-word mirror. All three dated maps assign it to highway 1709. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=33397&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L33398) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2165)

**Drawing and traversal.** 512 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 564,372 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLLLRRLRRRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRRLRRRRRL/highway`, `LRLRLLLRRLRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRRLRRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRRLRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRRLRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRRLRRRRRL 2196 4 -12 503911
```
<!-- /claim-evidence -->
