# LLRRRLLRLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d942a54e23fd153913b2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLLLR](../../images/LLRRRLLRLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 29,682 |
| Position and incoming heading | 29,683 |
| Full read/write event | 29,689 |
| Least period | 714 |
| Displacement (east, north) | (-5, -5) |

**Previously reported.** Volunteer 4,252 is the literal spelling. All three dated maps assign it to highway 343. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4252&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4253) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L284)

**Drawing and traversal.** 152 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 46,410 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLLLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLLR/highway`, `LLRRRLLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLLR 714 -5 -5 29689
```
<!-- /claim-evidence -->
