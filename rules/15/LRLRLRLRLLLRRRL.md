# LRLRLRLRLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/20acafc5771b3a6efe7f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRLLLRRRL](../../images/LRLRLRLRLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,133,276 |
| Position and incoming heading | 2,133,277 |
| Full read/write event | 2,133,279 |
| Least period | 398 |
| Displacement (east, north) | (+5, -3) |

**Previously reported.** Volunteer 18,261 is the whole-word mirror. All three dated maps assign it to highway 1068. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18261&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L18262) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L993)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,160,414 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRLLLRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLLLRRRL/highway`, `LRLRLRLRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLLLRRRL 398 5 -3 2133279
```
<!-- /claim-evidence -->
