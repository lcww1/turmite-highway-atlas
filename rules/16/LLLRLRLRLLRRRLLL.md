# LLLRLRLRLLRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRLRLLRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/76de258a2a347e0c8c2d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRLRLLRRRLLL](../../images/LLLRLRLRLLRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 34,733,639 |
| Position and incoming heading | 34,733,640 |
| Full read/write event | 34,733,644 |
| Least period | 562 |
| Displacement (east, north) | (+5, +3) |

**Previously reported.** Volunteer 58,199 is the whole-word mirror. All three dated maps assign it to highway 2533. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58199&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L58200) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1987)

**Drawing and traversal.** 100 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 34,817,556 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRLRLLRRRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRLRLLRRRLLL/highway`, `LLLRLRLRLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRLRLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRLRLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRLRLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRLRLLRRRLLL 562 5 3 34733644
```
<!-- /claim-evidence -->
