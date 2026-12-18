# LLLLRRLRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fc767a11510f8f85703e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRLRLLLLL](../../images/LLLLRRLRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,500,430 |
| Position and incoming heading | 4,500,431 |
| Full read/write event | 4,500,523 |
| Least period | 1,348 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 8,015 is the whole-word mirror. All three dated maps assign it to highway 554. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8015&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8016) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L295)

**Drawing and traversal.** 172 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 4,832,577 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRLRLLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRLLLLL/highway`, `LLLLRRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRLLLLL 1348 -6 -6 4500523
```
<!-- /claim-evidence -->
