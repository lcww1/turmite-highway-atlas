# Four follow-ups to the short-rule sweep

[Read the study](https://lcww1.github.io/turmite-highway-atlas/sweep-mechanisms.html) · [All evidence](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms) · [Formal proofs](https://github.com/lcww1/turmite-lean/tree/4b8b8e7e96eda1ac42ea5b54a083e0713ddb1173/studies/short-sweep/mechanisms) · [ZIP and checksum](https://github.com/lcww1/turmite-field-atlas/releases/tag/sweep-mechanisms-20261218)

These extracts support the Highway Atlas presentation. The Field Atlas holds the complete records, including the compact prepared boards and checks for the two memory laws.

| Exhibit | Data and interpretation |
|---|---|
| Three visits | [Events](events.csv) give physical clocks and half-turned coordinates. [Browser copy](events.js) supplies the two interactive paths. [Crossing profile](break.png) |
| Memory comparison | [Rectangle and 18-letter start](comparison.png) · [Strict threshold calculations](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/memory) |
| Two open 21-letter walks | [3,109 passages](test.csv) after seven billion moves. The last 1,024 reads match in every case. The interval duration was not predicted. |
| LLRR | [Doubling intervals and partial groups](bands.csv). The universal traffic estimates remain open. |
| Highway entrances | [56 prepared starts](checked.csv). A higher G count from a fully blank start remains open. |

From the Highway Atlas root run `python3 tools/verify_mechanisms.py`. Add `--field PATH` to compare all six extracts with the [publication commit](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63). This check concerns the displayed data. See the separate replay instructions for the simulations and kernel proofs.
