# LLRLLLRLLLRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLLRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/bfcdcf800e7ae881fc23.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRLLLRLLLLL](../../images/LLRLLLRLLLRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,161,829 |
| Position and incoming heading | 1,161,830 |
| Full read/write event | 1,161,845 |
| Least period | 504 |
| Displacement (east, north) | (+0, -4) |

**Previously reported.** Volunteer 64,443 is the whole-word mirror. All three dated maps assign it to highway 2729. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64443&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L64444) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1955)

**Drawing and traversal.** 94 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,290,744 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRLLLRLLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLLRLLLLL/highway`, `LLRLLLRLLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLLRLLLLL 504 0 -4 1161845
```
<!-- /claim-evidence -->
