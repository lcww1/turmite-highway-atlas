# LRLRLRLRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a6a1b4986bbffafcb184.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRLLLLL](../../images/LRLRLRLRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 302,645 |
| Position and incoming heading | 302,646 |
| Full read/write event | 302,646 |
| Least period | 442 |
| Displacement (east, north) | (+3, +5) |

**Previously reported.** Volunteer 8,021 is the whole-word mirror. All three dated maps assign it to highway 551. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8021&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8022) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L268)

**Drawing and traversal.** 140 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 407,789 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRLLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLLLLL/highway`, `LRLRLRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLLLLL 442 3 5 302646
```
<!-- /claim-evidence -->
