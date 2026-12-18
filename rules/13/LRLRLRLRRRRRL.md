# LRLRLRLRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0fb1c44fb4232190af82.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRRRRL](../../images/LRLRLRLRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 293,707 |
| Position and incoming heading | 293,708 |
| Full read/write event | 293,709 |
| Least period | 3,400 |
| Displacement (east, north) | (+24, +0) |

**Previously reported.** Volunteer 4,181 is the whole-word mirror. All three dated maps assign it to highway 340. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4181&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4182) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L303)

**Drawing and traversal.** 1,010 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 438,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRRRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRRL/highway`, `LRLRLRLRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRRL 3400 24 0 293709
```
<!-- /claim-evidence -->
