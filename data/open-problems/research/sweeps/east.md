# An invariant for the entire eastern strip

[One-contact test](turns.md) · [First-exit test](exits.md) · [Finite checker](east.py) · [Sweep pieces](README.md)

**Two eastward arrivals at a fixed column suffice.** Between them the eastern field sends the head back west at a prescribed depth. After the second arrival it forces exactly the required first exit. The eastern part of the lower field is regenerated at the next release. What remains is to control the two segments on the western side.

Use [the release and rectangle of the first-exit test](exits.md), starting from n = 400. Write j = R−x, d = n−y and p = n mod 2. Use the following constants.

| Word | Fixed column A | Depth h | Corner width w |
|---|---:|---:|---:|
| 1 | 0 | 6 | 30 |
| 2, rotated | 20 | 4 | 18 |

At x = A we have j = n. The western side is x < A. The two western conditions, in order, are

1. From release, until the first landing at x = A, remain inside the rectangle. Reach A at depth **h+1−p**.
2. After returning to x = A−1 at depth **h+p** facing west, until the next landing at x = A, remain inside the rectangle. Reach A at depth **h−1+p**.

Both landings at A face east. One may simply require the first exit of each western segment from the portion of the rectangle in x < A to be at the indicated site. Existence follows from the finite-box theorem. Apart from the rectangle and the two positions, the western segments are unrestricted. They may have unknown duration and change any colours at their departure sites.

## The release invariant

Retain the ordinary release conditions of the [first-exit test](exits.md) with k = 3. Add the following conditions on the eastern side.

* At depth 2 in order of increasing j from 0 to n the row is BDF followed by E throughout.
* At w ≤ j ≤ n the column reads E at depths 2 through h−1, F at h and I at h+1.
* At 0 ≤ j < w and 2 ≤ d ≤ 16 use the finite colour table for the release at 400+p. The checker defines these four tables by literal simulation from blank. The total per table is 450 or 270 sites.

The first release is checked from blank. The use of the next observed corner to define the odd table does not assume any further repetition. Closure in both directions is checked below.

## Three passages through a column

Take a column in w ≤ j ≤ n, put q = j mod 2 and list the colours at depths h−1,h,h+1. In chronological order, with both words, the only moves needed there are

| Direction | Arrival depth | Depth on reaching adjacent column | Colours after |
|---|---:|---:|---|
| East | h+1−q | h+q | EGJ |
| West | h+1−q | h+q | EHK |
| East | h−1+q | h−q | FIK |

Each passage takes two moves and preserves the horizontal heading. For example on the first passage the two reads are I,F for even j and F,I for odd j. The turns are left on I and right on F. On the return the cells have advanced to J and G, reversing both turns. The third passage uses E and H. Each output depth matches the next column's input because q flips. Thus the first western condition forces an entire eastbound crossing. Since w is even, both eastbound passages enter the corner at (j,d) = (w−1,h).

## The finite corner

Starting at that entrance, stop as soon as j leaves [2,w−1]. The checker uses exactly the supplied table and retains all writes between passages. No departure during either passage leaves depths 2 through 16. The first passage takes 10 moves and lands facing west at (w,h+1), initiating the westward passage in the table above. Consequently the head returns to x = A−1 at depth h+p exactly 4(n−w+1)+10 moves after its first arrival at A.

After the second western condition the second eastbound crossing leads to the following second corner passage.

| Word | Parity of n | Corner moves | Exit (j,d), heading east |
|---|---|---:|---|
| 1 | even | 220 | (1,14) |
| 1 | odd | 196 | (1,16) |
| 2 | even | 220 | (1,16) |
| 2 | odd | 164 | (1,14) |

These locations are precisely the required first exits. All earlier eastern positions were in the rectangle. The two western conditions cover every remaining position before exit.

## Regeneration

The regular 65-move climb and sweeps now follow by [the handoff argument](exits.md). At the next release each old site has coordinates (j+1,d+1). No regular sweep after the climb touches new depths ≥ 3 in the eastern half. The additional west sweep for word 2 is far west of A.

* The depth-2 row is restored by the top sweep. In the interior each old S supplies DD, turned to EE by T, and each old T supplies EE, preserved by S. The rightmost three cells BDF follow from the corner climb and entry, as in [the row formation argument](gates.md#formation-of-the-third-row). The active western segments never reached depths 0 or 1.
* For the new corner at depths 3 through 16 the checker compares each colour to the old post-climb colour at (j−1,d−1). The old column j = −1 was virgin before the climb. The checker also compares the old column w−1 with the requirements of the new strip at j = w.
* Everywhere else in the strip the triple EFI became FIK. The E just above, at depth h−2, was untouched. The shift therefore restores EFI and all required E cells at new depths ≥ 3. K has dropped below the required range.

Thus the two western conditions at every stage would exclude every forbidden first exit and give zero velocity and no highway by [the record-gap argument](exits.md#why-this-proves-the-implication). The eastern induction makes no assertion that the western conditions hold forever.

Run `python3 -B east.py` beside `handoff.py`. The [Lean passage theorem](Strip.lean) handles each uniform passage. It proves the final pose after twice the column count, the resulting colours, confinement of all departures and preservation outside the three rows of the strip. The two corner calculations and the regeneration argument use Python and paper.
