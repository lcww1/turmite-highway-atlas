# LRLRLRLLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/11e403305adbe07cfc24.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLLRLRRL](../../images/LRLRLRLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 507,258 |
| Position and incoming heading | 507,259 |
| Full read/write event | 507,269 |
| Least period | 1,080 |
| Displacement (east, north) | (+4, +12) |

**Previously reported.** Volunteer 4,821 is the whole-word mirror. All three dated maps assign it to highway 373. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4821&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4822) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L293)

**Drawing and traversal.** 348 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 646,200 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLLRLRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRLRRL/highway`, `LRLRLRLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRLRRL 1080 4 12 507269
```
<!-- /claim-evidence -->
