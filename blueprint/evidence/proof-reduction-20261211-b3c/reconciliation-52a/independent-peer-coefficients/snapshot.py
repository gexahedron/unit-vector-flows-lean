import subprocess,json,hashlib
from pathlib import Path
R=Path('/Users/n.ulyanov/.codex/worktrees/proof-reduction-integration-20261211/jain1');P=Path(__file__).resolve().parent
ref='3326f87a90d038e909c6ad5cd47c7e1cd615213c';prefix='blueprint/evidence/proof-reduction-20261211-b3c/'
names=['agents/homotopy-gluing/report.md','agents/homotopy-gluing/frozen-source-addendum.md','agents/homotopy-gluing/frozen-source-bindings.json','agents/homotopy-gluing/full-scope-compact-addendum.md','agents/homotopy-gluing/full-scope-compact-source-bindings.json','agents/homotopy-gluing/value-uniqueness-addendum.md','agents/homotopy-gluing/value-uniqueness-source-bindings.json','agents/referee-nonlinear/report.md','agents/referee-nonlinear/source-bindings.json','agents/referee-nonlinear/original-contracts.json','agents/referee-value/report.md','agents/referee-value/source-bindings.json','agents/referee-value/original-contracts.json','agents/continuation-index-raw/continuation-index-raw-coefficients-20261211-b3c.md','agents/referee-composition/report.md']
manifest={}
for name in names:
 b=subprocess.check_output(['git','show',ref+':'+prefix+name],cwd=R)
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);manifest[prefix+name]=hashlib.sha256(b).hexdigest()
b=subprocess.check_output(['git','show',ref+':paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex'],cwd=R);(P/'peer-paper.tex').write_bytes(b);manifest['paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex']=hashlib.sha256(b).hexdigest()
(P/'snapshot.json').write_text(json.dumps({'peer':ref,'files':manifest},indent=2)+'\n')
print('Saved',len(manifest),'read-only peer source files')
