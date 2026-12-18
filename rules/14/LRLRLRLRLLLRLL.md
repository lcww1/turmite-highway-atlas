# LRLRLRLRLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3f2f9098001ffe91e216.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRLLLRLL](../../images/LRLRLRLRLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 20,242 |
| Position and incoming heading | 20,243 |
| Full read/write event | 20,243 |
| Least period | 732 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 14,165 is the whole-word mirror. All three dated maps assign it to highway 870. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14165&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14166) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L566)

**Drawing and traversal.** 189 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 24,156 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRLLLRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLLLRLL/highway`, `LRLRLRLRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLLLRLL 732 -6 6 20243
```
<!-- /claim-evidence -->
