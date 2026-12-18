# LLRRRLRRRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8d56ae61965f0d576c66.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRRLRLLL](../../images/LLRRRLRRRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,324,433 |
| Position and incoming heading | 1,324,434 |
| Full read/write event | 1,324,434 |
| Least period | 7,652 |
| Displacement (east, north) | (-18, -18) |

**Previously reported.** Volunteer 14,883 is the whole-word mirror. All three dated maps assign it to highway 913. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14883&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14884) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L618)

**Drawing and traversal.** 1,316 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 1,857,735 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRRLRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRRLRLLL/highway`, `LLRRRLRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRRLRLLL 7652 -18 -18 1324434
```
<!-- /claim-evidence -->
