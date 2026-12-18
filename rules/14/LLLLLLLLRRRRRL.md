# LLLLLLLLRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/40dc15f391bb136464de.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLLRRRRRL](../../images/LLLLLLLLRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,553,113 |
| Position and incoming heading | 8,553,114 |
| Full read/write event | 8,553,352 |
| Least period | 3,636 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 8,447 is the whole-word mirror. All three dated maps assign it to highway 573. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8447&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8448) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L612)

**Drawing and traversal.** 304 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 8,865,268 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLLRRRRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRRRRRL/highway`, `LLLLLLLLRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRRRRRL 3636 6 -6 8553352
```
<!-- /claim-evidence -->
