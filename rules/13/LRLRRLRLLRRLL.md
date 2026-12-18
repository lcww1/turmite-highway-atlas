# LRLRRLRLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b1fc4cbfd23a7ab6e33d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLLRRLL](../../images/LRLRRLRLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,099 |
| Position and incoming heading | 5,100 |
| Full read/write event | 5,100 |
| Least period | 422 |
| Displacement (east, north) | (+3, -5) |

**Previously reported.** Volunteer 6,565 is the whole-word mirror. All three dated maps assign it to highway 467. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6565&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6566) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L264)

**Drawing and traversal.** 143 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 7,174 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLLRRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLRRLL/highway`, `LRLRRLRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLRRLL 422 3 -5 5100
```
<!-- /claim-evidence -->
