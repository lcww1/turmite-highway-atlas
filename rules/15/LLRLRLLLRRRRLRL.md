# LLRLRLLLRRRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/576260fad54073221a4e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRRRRLRL](../../images/LLRLRLLLRRRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 33,218,488 |
| Position and incoming heading | 33,218,489 |
| Full read/write event | 33,219,054 |
| Least period | 1,252 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 20,715 is the whole-word mirror. All three dated maps assign it to highway 1181. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=20715&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L20716) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1125)

**Drawing and traversal.** 308 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 33,548,149 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRRRRLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRRRLRL/highway`, `LLRLRLLLRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRRRLRL 1252 6 6 33219054
```
<!-- /claim-evidence -->
