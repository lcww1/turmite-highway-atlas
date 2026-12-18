# LLLLLLLRRLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/25f0698c14ff8f96fd9a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRRLLRRRL](../../images/LLLLLLLRRLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 162,046 |
| Position and incoming heading | 162,047 |
| Full read/write event | 163,225 |
| Least period | 2,404 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 18,047 is the whole-word mirror. All three dated maps assign it to highway 1060. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18047&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L18048) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1152)

**Drawing and traversal.** 100 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 310,116 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLRRLLRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRLLRRRL/highway`, `LLLLLLLRRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRLLRRRL 2404 6 6 163225
```
<!-- /claim-evidence -->
