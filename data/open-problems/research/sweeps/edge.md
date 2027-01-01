# Word 1 · The moving left edge of the regular strip

[The eastern strip](east.md) · [Local checker](edge.py) · [Blank replay](joins.cpp)

**One contact at the moving edge suffices.** The required position and local colours are listed below. Once they hold the entire rest of the excursion is forced, and the edge on the next release either stays fixed or moves one column west. The remaining task is to prove this first contact condition from the part of the field west of the edge.

## Locate the edge before the excursion

Use word 1 with the release conditions of [the eastern strip](east.md), R = n, H = n−6. Call a column intact if its colours from y = H−1 through n−2 in that order are `IFEEEE`. At release take X to be the leftmost start of the unbroken run of intact columns ending at R−30. The blank replay gives X = −187 at n = 400. Put

    q = (n−X) mod 2,     b = X−q.

Thus b is the rightmost column at or west of X with the parity of n. Initially q = 1. Here b is the location of the turn and is computed from the release field alone.

## The one remaining contact test

Up to the first landing at x = X stay in [−n−1,X−1] × [−n,n−2]. Require that landing to occur at y = H−1+q. Its heading is necessarily east. This is a first-exit test on a finite box, so no time assumption enters.

At the landing, before any departure there, require one row of the following table. Each four-letter entry gives the colours from y = H−2 through H+1 in order, at the indicated column. A star leaves a site free. V may be K or L. Require the cells at x = b, y = H+2 through n−2 to be E. For the long turn the latter requirement can be omitted.

| Turn | q | b−3 | b−2 | b−1 | b | b+1 |
|---|---:|---|---|---|---|---|
| Short | 0 | | | `**FE` | `*IFE` | |
| Medium | 1 | | | `**FE` | `VHGE` | `KIFE` |
| Long | 1 | `**FE` | `*JGE` | `*HG*` | `VHG*` | `KIFE` |

The IFE at X is automatic, as are all intact columns to its right. The K immediately below it for q = 1 is automatic too. Include this K in the release invariant. It holds in the initial blank replay and the update below restores it.

## Proof and update

The column rule in [the eastern proof](east.md#three-passages-through-a-column) works all the way from X. It forces the first eastbound passage and the ten-move turn at the eastern corner. The return crosses every column strictly east of b and arrives facing west at (b,H−1). When q = 0 it has yet to pass through X on the return. When q = 1 it has just traversed X, advancing the J there on row H−1 to K.

The [checker](edge.py) starts from only the specified entries. It applies the outbound passage at X and, for q = 1, its return passage. Then it checks the turn to (b+1,H) facing east. These turns use only columns b−3 through b+1 and rows H−2 through H+1. The two values of V are both covered. All remaining columns follow the second eastbound rule, including X for q = 1. The last eastern corner gives exactly the [allowed first exit](exits.md), followed by the climb and the next sweeps. Thus there is no further western condition.

At the next release the roles of the old rows H,H+1 are I,F. The E cells above are preserved through n−2 and the new depth-2 row is E in this region. The finite calculation gives the following values after the turn and the final passage where applicable.

| Turn | Moves | Columns now showing I,F | Old H colour just to their left | Next X | Next q |
|---|---:|---|---|---|---:|
| Short | 6 | b | G | b = X | 1 |
| Medium | 14 | b,b+1 | G | b = X−1 | 1 |
| Long | 30 | b+1 | K | b+1 = X | 0 |

Every other column farther east through the new strip is supplied by the eastern proof. The G or K excludes any further extension to the west, proving exactness. Both turns producing next q = 1 leave K on the old row H−1 at the new X. This is exactly the extra cell needed below the intact column next time. The distance X−(−n) starts at 213 and never decreases, so the turn is always inside the rectangle. X remains negative.

Consequently a sequence satisfying the test consists of medium turns and long–short pairs, allowing a final incomplete pair for a finite prefix. At release X equals −187 minus the number of completed medium turns since row 400. There is no claim here that the test holds forever or that every such sequence occurs.

Run `python3 -B edge.py` next to `handoff.py`. In the independent blank check `joins.cpp` the variable j denotes b. The code locates X afresh at each release, checks its predicted value, the first contact and roof, and verifies the corresponding turn by its actual read sequence. The local proof and finite replay are outside Lean.
