"""Read Lean's project-only reference index and display reachability from a theorem."""
from pathlib import Path
from collections import Counter, defaultdict, deque
import sys

def parse(src):
    rows = []
    for line in src.decode("utf8").splitlines():
        mod, kind, name, a, b, refs = line.split("\t")
        rows.append((mod, kind, name, int(a), int(b),
                     [int(i) for i in refs.split(",") if i]))
    for m, k, key, a, b, links in rows:
        if not m or not key or a < 0 or b < a or any(i < 0 or i >= len(rows) for i in links):
            raise ValueError(f"Invalid row for {m} {key}")
    return rows

def local_target(rows, name):
    hits = [i for i, row in enumerate(rows) if row[2] == name]
    if len(hits) != 1:
        raise ValueError("Expected a unique project declaration for " + name)
    return hits[0]

def walk(rows, start):
    """A shortest reference path to each reachable declaration, stored by predecessor."""
    prev = {start: None}
    queue = deque([start])
    while queue:
        i = queue.popleft()
        for j in rows[i][5]:
            if j not in prev:
                prev[j] = i
                queue.append(j)
    return prev

def report(rows, name="Erdos1183.part_I", destinations=()):
    idx = local_target(rows, name)
    prev = walk(rows, idx)
    print(name)
    print("Reachable including the starting declaration")
    print(len(prev), "local declarations including", sum(rows[i][1]=="thm" for i in prev),
          "theorems in", len({rows[i][0] for i in prev}), "modules")
    for target in destinations:
        end = local_target(rows, target)
        if end not in prev:
            raise ValueError(f"No path from {name} to {target}")
        path = []
        while end is not None:
            m, k, key, a, b, refs = rows[end]
            path.append(f"{key} ({m}.lean" + (f" L{a}" if a else "") + ")")
            end = prev[end]
        print("\n  -> ".join(reversed(path)))

def graph(rows, files, names, targets, counts=None):
    """Compact the index to source lines for the HTML reader."""
    source_numbers = {m: i for i, m in enumerate(names)}
    if set(source_numbers) != {row[0] for row in rows}:
        raise ValueError("Index differs from module list")
    if counts is not None and Counter(r[0] for r in rows) != counts:
        raise ValueError("Index differs from replay counts")
    lengths = {m:len(files[m+".lean"].decode("utf-8-sig").rstrip().splitlines()) for m in names}
    groups = defaultdict(list)
    for i, (m,k,key,a,b,links) in enumerate(rows):
        if b > lengths[m]:
            raise ValueError("Source location outside " + m)
        if a > 0:
            groups[m,a].append(i)
    ids = {}
    items = []
    batches = []
    for (m,a), same in sorted(groups.items()):
        rep = min(same, key=lambda i:(rows[i][1]=="ctor",len(rows[i][2]),rows[i][2]))
        for i in same:
            ids[i] = len(items)
        batches.append(same)
        items.append([source_numbers[m],a,max(rows[i][4] for i in same),rows[rep][2],rows[rep][1],[]])
    for i, same in enumerate(batches):
        visited = set(same)
        stack = [j for k in same for j in rows[k][5]]
        uses = set()
        while stack:
            j = stack.pop()
            if j in visited:
                continue
            visited.add(j)
            if j in ids:
                uses.add(ids[j])
            else:
                stack.extend(rows[j][5])
        items[i][5] = sorted(uses)
    for name in set(targets):
        idx = local_target(rows, name)
        if rows[idx][1] != "thm" or idx not in ids or items[ids[idx]][3]!=name:
            raise ValueError("Missing theorem " + name)
    return items

if __name__ == "__main__":
    src = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("links.tsv")
    args = sys.argv[2:] or ["Erdos1183.part_I","TransferConnect.transfer","MonitorLists.experiments"]
    report(parse(src.read_bytes()),args[0],args[1:])
