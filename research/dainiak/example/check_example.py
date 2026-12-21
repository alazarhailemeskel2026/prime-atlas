"""Direct checks on the saved graph, using the standard library."""
from pathlib import Path
from runpy import run_path
import json
base=Path(__file__).resolve().parent
g=run_path(str(base/'build_graph.py'))
data=json.loads((base/'million.json').read_text(encoding='utf8'))
adj=[sum(1<<i for i in col) for col in data['left_neighbors']]
if g['construct'](1000003)!=(data['stats'],data['point_names'],adj):raise ArithmeticError('Graph mismatch')
for name in ['ideals_direct','mis_direct']:
    count=g[name](adj)
    if count!=1000003:raise ArithmeticError(name)
    print(name,count)
