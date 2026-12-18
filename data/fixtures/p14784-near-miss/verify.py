"""Run the two bounded ant walks in fixture.json. Requires only Python 3."""
import argparse
import importlib.util
import json
from pathlib import Path

HEADINGS = "NESW"
DELTAS = ((0, 1), (1, 0), (0, -1), (-1, 0))


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def walk(rule, cells, start, moves):
    board = dict(cells)
    x, y, facing = start
    h = HEADINGS.index(facing)
    poses = [tuple(start)]
    reads = []
    for _ in range(moves):
        c = board.get((x, y), 0)
        reads.append(c)
        board[x, y] = (c + 1) % len(rule)
        h = (h + (1 if rule[c] == "R" else -1)) % 4
        dx, dy = DELTAS[h]
        x, y = x + dx, y + dy
        poses.append((x, y, HEADINGS[h]))
    return poses, reads


def check_tim(path, rule, cells, start, poses, reads):
    spec = importlib.util.spec_from_file_location("tim_hwy", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    east, north, heading = start
    # Tim uses east/south. The physical rule and compass headings are identical.
    board = {(x, -y): c for (x, y), c in cells.items() if c}
    _, end, rows = module.run(rule, board, (east, -north, HEADINGS.index(heading)), len(reads))
    physical = [(x, -y, HEADINGS[h]) for x, y, h, _ in rows]
    physical.append((end[0], -end[1], HEADINGS[end[2]]))
    require(physical == poses and [r[3] for r in rows] == reads, "Tim's walker disagrees")


def first_difference(a, b):
    return next((i for i, (u, v) in enumerate(zip(a, b)) if u != v), None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace", action="store_true", help="print every departure and the landing")
    parser.add_argument("--tim-hwy", type=Path, help="also check both walks with Tim's hwy.py")
    options = parser.parse_args()
    fixture = json.loads(Path(__file__).with_name("fixture.json").read_text())
    rule = fixture["rule"]
    start = fixture["start_pose"]
    expected = fixture["expected"]
    moves = expected["first_different_position"]
    poses, reads, turns = {}, {}, {}
    for col, name in enumerate(("reference", "near_miss"), start=2):
        cells = {(row[0], row[1]): row[col] for row in fixture["cells"]}
        poses[name], reads[name] = walk(rule, cells, start, moves)
        turns[name] = "".join(rule[c] for c in reads[name])
        require(reads[name] == expected[name + "_reads"], name + ": colour trace differs")
        require(poses[name][-1] == tuple(expected[name + "_end_pose"]), name + ": landing differs")
        if options.tim_hwy:
            check_tim(options.tim_hwy, rule, cells, start, poses[name], reads[name])

    ref, miss = "reference", "near_miss"
    colour = first_difference(reads[ref], reads[miss])
    turn = first_difference(turns[ref], turns[miss])
    position = first_difference([p[:2] for p in poses[ref]], [p[:2] for p in poses[miss]])
    require((colour, turn, position) == tuple(expected[k] for k in
            ("first_wrong_read", "first_different_turn", "first_different_position")), "boundary differs")
    require(poses[ref][:position] == poses[miss][:position], "poses diverged sooner")
    require(poses[ref][turn] == tuple(expected["last_shared_pose"]), "last shared pose differs")
    require(turns[ref][:turn] == expected["shared_turns"], "shared turns differ")
    clock = fixture[miss]["entry_step"]
    if options.trace:
        print("offset  reference / near-miss (east,north,heading)    read    turn")
        for i in range(moves):
            print(f"{i:>3}  {poses[ref][i]} / {poses[miss][i]}    "
                  f"{reads[ref][i]}/{reads[miss][i]}       {turns[ref][i]}/{turns[miss][i]}")
        print(f"{moves:>3}  {poses[ref][-1]} / {poses[miss][-1]}    landing")
    print(f"First wrong read: {clock + colour:,} (offset {colour}), "
          f"{reads[miss][colour]} vs reference {reads[ref][colour]}.")
    print(f"Shared turns: {turns[ref][:turn]}. First different turn: {clock + turn:,} "
          f"(offset {turn}), {turns[miss][turn]} vs reference {turns[ref][turn]}.")
    print(f"First different position: {clock + position:,} (offset {position}), "
          f"{poses[miss][-1]} vs reference {poses[ref][-1]}.")
    if options.tim_hwy:
        print("Tim's walker matched every read, heading and position on both boards.")


if __name__ == "__main__":
    main()
