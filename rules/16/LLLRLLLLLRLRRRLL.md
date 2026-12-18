# LLLRLLLLLRLRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLLRLRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ddb3a411f501ab3f9a24.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLLLLRLRRRLL](../../images/LLLRLLLLLRLRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,746,468 |
| Position and incoming heading | 11,746,469 |
| Full read/write event | 11,746,840 |
| Least period | 720 |
| Displacement (east, north) | (-2, -6) |

**Previously reported.** Volunteer 50,679 is the whole-word mirror. All three dated maps assign it to highway 2293. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50679&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L50680) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2034)

**Drawing and traversal.** 123 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 11,920,080 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLLLLRLRRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLLRLRRRLL/highway`, `LLLRLLLLLRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLLRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLLRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLLRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLLRLRRRLL 720 -2 -6 11746840
```
<!-- /claim-evidence -->
