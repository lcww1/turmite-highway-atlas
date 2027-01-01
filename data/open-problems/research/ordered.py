"""Exact crossing lists. A pair of vertices may have several height offsets."""
from collections import deque


def need(ok, detail):
    if not ok:
        raise ValueError(detail)


def segment(rule, board, y, side):
    """One incoming crossing followed by two moves in this column."""
    turn = 1 if rule[board.get(y, 0)] == "L" else -1
    vertical = turn if side == 0 else -turn
    board[y] = (board.get(y, 0) + 1) % len(rule)
    y += vertical
    turn = 1 if rule[board.get(y, 0)] == "L" else -1
    board[y] = (board.get(y, 0) + 1) % len(rule)
    return y, int(-vertical * turn == 1)


def verify(rule, left, right, offset):
    """Verify a proposed arrow directly, checking full chronology."""
    if not offset % 2:
        return False
    for word in (left,right):
        if len(word) % 2 != 1 or word[0] != 0 or any((v-j)%2 for j,v in enumerate(word)):
            return False
    lists = (left, tuple(a+offset for a in right))
    used = [0,0]
    side = 0
    board = {}
    while used[side] < len(lists[side]):
        y = lists[side][used[side]]
        used[side] += 1
        y, side = segment(rule, board, y, side)
        if used[side] == len(lists[side]) or lists[side][used[side]] != y:
            return False
        used[side] += 1
    return side == 1 and used == list(map(len, lists))


def graph(rule, cap, width):
    """Generate by appending one arrival and computing its departure."""
    bound = 2 * cap - 1
    def arrows(left, right, side, old):
        word = (left,right)[side]
        if len(word) == bound:
            return
        lo,hi = (max(word)-width,min(word)+width) if word else (0,0)
        for y in range(lo+(lo%2),hi+1,2):
            board = old.copy()
            z, out = segment(rule, board, y, side)
            a,b = (left+(y,),right) if side == 0 else (left,right+(y,))
            c = (a,b)[out] + (z,)
            if len(c)>bound or max(c)-min(c)>width:
                continue
            if out == 0:
                a = c
            else:
                b = c
                yield a, tuple(x-b[0] for x in b), b[0]
            yield from arrows(a,b,out,board)
    return arrows((),(),0,{})


def analyse(cap, width):
    edges = {}
    indegree = {}
    count = 0
    for a,b,d in graph("LLRRL",cap,width):
        need(verify("LLRRL",a,b,d), (a,b,d))
        edges.setdefault(a,[]).append(b)
        indegree.setdefault(a,0)
        indegree[b]=indegree.get(b,0)+1
        count += 1
    # Isolated vertices have no influence. Kahn's algorithm also detects cycles.
    depth = {a:0 for a in indegree}
    queue = deque(a for a in indegree if not indegree[a])
    while queue:
        a = queue.popleft()
        for b in edges.get(a,[]):
            indegree[b] -= 1
            depth[b] = max(depth[b],depth[a]+1)
            if not indegree[b]:
                queue.append(b)
    return (cap,width,len(indegree),count,"cycle" if any(indegree.values()) else max(depth.values(),default=0))


def decision(cap):
    """All-width decision for a fixed cap, assuming enough memory and stack."""
    need(cap >= 1, cap)
    n = 1
    while True:
        data = analyse(cap, 3 * (n+1) * (2*cap-1))
        if data[-1] == "cycle":
            return True, n, data
        if data[-1] < n:
            return False, n, data
        n += 1


def control():
    a = (0,1,-4,-3,0,-1,0,-3,-2,-3,-4,-5,-4,-7,-8,-7,-2,-5,-4)
    b = (0,1,0,-1,-2,-1,-4,-3,-4,-5,-6,-5,-4,-5,-2,-3,-4,-3,-2,-1,-2,-7,-6,-5,-4,-5,-6,-7,-8,-7,-6,-5,-2)
    need(verify("LR",a,b,-1) and verify("LR",b,a,-1),"LR control")
    need(not verify("LLRRL",a,b,-1),"wrong rule")
    need(not verify("LR",a,b,1),"wrong height")


if __name__=="__main__":
    control()
    need(decision(3) == (False,2,(3,45,1476,1475,1)), "all-width control")
    print("cap,width,incident,arrows,longest")
    for k in range(1,7):
        for w in (2,4,6):
            print(*analyse(k,w),sep=",",flush=True)
