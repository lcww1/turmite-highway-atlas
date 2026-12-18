# LLRLRLLLRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/cce7e009ce23ba64fe34.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLRLLL](../../images/LLRLRLLLRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,548,168 |
| Position and incoming heading | 8,548,169 |
| Full read/write event | 8,548,172 |
| Least period | 3,164 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 15,083 is the whole-word mirror. All three dated maps assign it to highway 492380. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15083&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15084) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L610)

**Drawing and traversal.** 644 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 8,623,132 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLLL/highway`, `LLRLRLLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLLL 3164 6 -6 8548172
```
<!-- /claim-evidence -->
