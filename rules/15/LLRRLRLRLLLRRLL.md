# LLRRLRLRLLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b4555ec4ea4b91708054.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLRLLLRRLL](../../images/LLRRLRLRLLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,799 |
| Position and incoming heading | 10,800 |
| Full read/write event | 10,800 |
| Least period | 4,058 |
| Displacement (east, north) | (+15, -15) |

**Previously reported.** Volunteer 26,451 is the whole-word mirror. All three dated maps assign it to highway 1417. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26451&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26452) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1161)

**Drawing and traversal.** 734 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 20,290 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRLRLLLRRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLLRRLL/highway`, `LLRRLRLRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLLRRLL 4058 15 -15 10800
```
<!-- /claim-evidence -->
