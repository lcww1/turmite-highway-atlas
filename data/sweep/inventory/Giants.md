# Three long highways from related words

[Results](README.md) · [Site-history test](Proof.md) · [All numerical values](out/three.csv) · [Reproduction](Reproduce.md)

Take the 15-letter word `LLRLRRLRRRLLLLL` and append L twice, one letter at a time. Starting on blank, the resulting routes have remarkably similar margins and very different least periods.

| Name | Literal word | Least period | Drift east, north | Signed winding |
|---|---|---:|---|---:|
| A | `LLRLRRLRRRLLLLL` | 34,911,892 | (−4,368, −4,368) | −396,342 |
| B | `LLRLRRLRRRLLLLLL` | 1,769,928 | (−336, +336) | −19,724 |
| U | `LLRLRRLRRRLLLLLLL` | 320,374,420 | (+19,320, −19,320) | −3,645,660 |

The [Atlas comparison of A](https://lcww1.github.io/turmite-highway-atlas/fifteen.html#LLRLRRLRRRLLLLL) and [B](https://lcww1.github.io/turmite-highway-atlas/sixteen.html#LLRLRRLRRRLLLLLL) had already noted their common 14-cell drawing shift. Here we compare every edge, construct transferable starting patterns and test one further L. Winding is the number of right turns minus left turns divided by four in the literal word. The volunteer representation mirrors each of these three words.

## The blank starts separate early

At clock 140, the head is north at (0,0) after fifteen departures from that cell. A reads 0 and B reads 15. Both choose L. At clock 148, the same position and heading recur after seventeen departures there. A reads 2 and chooses R. B reads 1 and chooses L. The first differing positions are at time 149. [The first 149 reads](out/first-reads.csv)

| Word | First repeating position | First repeating pose | First repeating old colour at translated pose |
|---|---:|---:|---:|
| A | 37,866,034 | 37,866,035 | 37,866,039 |
| B | 65,141,344 | 65,141,345 | 65,141,349 |
| U | 58,839,766 | 58,839,767 | 58,839,770 |

## Finite starts can transfer both earlier paths

Let K denote the largest number of departures in one class of sites modulo full drift. In the [site-history test](Proof.md), K is exactly the number of initial letters needed from a rule's infinite repetition. A and B have K = 17 and agree over those 17 letters. Either path can therefore be followed by any of A, B or U, and by every longer word beginning with U.

| Ordered path | K | Painted cells at optimum | Cut after the full onset | Drift from the supplied seed | Largest painted label |
|---|---:|---:|---:|---|---:|
| [A seed](out/seed-15.csv) | 17 | 4,609 | 29,710,258 | (−4,368, +4,368) | 12 |
| [B seed](out/seed-16.csv) | 17 | 2,663 | 1,038,340 | (−336, −336) | 11 |
| [U seed](out/seed-17.csv) | 22 | 10,886 | 137,460,634 | (−19,320, +19,320) | 14 |

These are three separate starting boards, each with the head at (0,0) facing north. A and B need different cuts. In all three exported seeds the initial raw label plus remaining departures at every **painted** site is at most 17. The first two routes also meet this bound at every unpainted site, checked directly on the forward rays. U has unpainted sites needing 22 departures. An initial rank that is valid before reduction modulo the palette gives a single common assignment. Checking the possible periodic prefixes rules out any compatible length below 15 for A or B, and below 17 for U.

Using U as the literal rule, all three seeded runs matched the proposed turns and displacements for two complete periods. The [eleven prime-factor comparisons](out/extension/least.csv) give actual conflicting outgoing headings at all lags P/q, proving the least periods for these starts. The general transfer argument proves continuation forever.

## Exact margins for A and B

![Two strips, their shared missing edges and crossing averages](out/giant-margins.png)

Compare the *infinite periodic drawings*, formed by translating the period edges by all integer multiples of their drift. Ignore traversal order and crossing multiplicity until stated. A diagonal gap k separates levels k and k+1, with levels given by y−x for A and y+x for B and U. A spans gaps −775 through −52. B spans −624 through −131. Across a 14-cell repeat of a diagonal there are 28 possible undirected edges per gap.

The two strips have widths 724 and 494. Each omits exactly 83 edge positions per repeat. In order from the low margin, the first six gaps omit 24, 22, 8, 6, 0 and 2. From the high end the first two gaps omit 14 and 7. The remaining 716 and 486 interior gaps are complete. The smallest shifts along the two margins are seven and two, forcing 14 for their union.

Here is an exact operation on the edge sets. Retain the lowest m gaps of A, remove the next 230 and retain the rest. Map low edges by (x,y) → (y,−x+151), and high edges by (x,y) → (y,−x−79). The images are precisely the occupied edges of B for every integer 6 ≤ m ≤ 492. Thus 487 possible cuts work for this alignment. The data verify the [83 absent edges](out/gaps.csv) individually.

Counting crossings gives a stricter comparison. Average over 312 spatial repeats in one period of A and 24 in B. Allow an additional phase shift along the margins. The best alignments agree on the first 32 gaps at the low end and the first 10 at the high end. The shifts minimising the low and high discrepancies need not coincide. The smallest translations preserving *all* crossing multiplicities have the full drift magnitudes. [Shift table](out/alignment.csv)

## A further L from blank

The [local test plan](PLAN17.md) asked whether U would enter either earlier route within one billion moves and whether it would preserve the two margins with a least shift of 14. Before simulation we found that volunteer number [130123](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=130123&fields=1023) in each of the three pinned maps had already been assigned descriptor 492391. It reports period 320,374,420 and absolute drift components 19,320, with winding +3,645,660 in its mirrored orientation. The [amendment](AMENDMENT17.md) therefore added that period above the initial 40-million search ceiling. The one-billion-move budget stayed fixed per orientation. This was a targeted check of an existing report. [Source names, hashes and recovered assignment](checks/prior17.log)

Independent literal and mirrored blank runs agree byte for byte on one billion old colours. Their x coordinates and headings reflect as expected. Separately, direct blank replay at the recovered onset, forward propagation, and reconstruction from the ordered path agree. U has its own least period. Both earlier ordered routes are therefore ruled out as permanent continuations from blank. Its 29,146,980 site classes include 644 with 22 departures each.

![Combined 14- and 30-cell structures in the third giant](out/third-giant.png)

**The predicted 14-cell shift fails.** U spans 1,510 gaps, from −118 through 1,391. Rotate B by a half-turn. For the lower 247 gaps of B use (x,y) → (−x−8,−y+776), for its upper 247 use (x,y) → (−x−8,−y−240). This exchanges the margins. Insert 1,016 complete gaps between the two sets of retained edges. The transformed drawing matches U except for 14 missing edges out of 634,200 possible positions in a 210-cell repeat. Exactly 1,245 other omissions are shared at the margins.

Every extra omission occurs between x+y = −97 and −96. From the lower endpoint the missing step is east, with −x = 2 or 7 modulo 30. These two residues have least shift 30. The two old margin shifts of seven and two combine with 30 to force **210** along each axis. The occupied edge count is 15 × (28 × 1,510 − 83) − 14 = **632,941**. One ordered period spans 92 drawing repeats. [Additional omissions](out/extension/extra-holes.csv) · [Least shifts by gap](out/extension/gaps-periods.csv)

Each lower endpoint of an extra missing edge is used three times. On x+y = −96 and −95, the sites with −x = 29 modulo 30 are used 19 and 22 times respectively. The spatial coincidences alone do not establish a causal relation between the extra omissions and long histories.

## Why neither shorter rule can reproduce U

The [22 departures at (19,231, −19,326)](out/extension/obstruction.csv) occur between clocks 275,995,393 and 276,192,409. Their local turn sequence is

```text
LLRLRRLRRRLLLLLLLLLRLR
```

No cycled initial label of A or B gives this sequence. Starting at label 0 gives their longest matches. At visit 18 A chooses R where L is needed, and at visit 19 B does the same. Neither complemented word matches more than four initial turns. [All 62 failed starting colours](out/extension/shorter.csv)

This rules out the same ordered route even with arbitrary initial colours, arbitrary rotations of these words and any cyclic cut of the trajectory. Copies of the obstructing site occur arbitrarily far along the route. Conversely, every word whose repetition starts with these 22 letters supports all three paths. The only matching word lengths at most 22 are 17 and 22.

