# LRLRLRLRRRRRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0956647b40afa1e301a9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRRRRRLLR](../../images/LRLRLRLRRRRRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 645,516 |
| Position and incoming heading | 645,517 |
| Full read/write event | 645,519 |
| Least period | 19,680 |
| Displacement (east, north) | (-24, -78) |

**Previously reported.** Volunteer 40,874 is the literal spelling. All three dated maps assign it to highway 1992. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=40874&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L40875) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2213)

**Drawing and traversal.** 5,469 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,166,166 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRRRRRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRRRLLR/highway`, `LRLRLRLRRRRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRRRLLR 19680 -24 -78 645519
```
<!-- /claim-evidence -->
