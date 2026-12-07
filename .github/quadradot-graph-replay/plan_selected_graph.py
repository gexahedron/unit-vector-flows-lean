from pathlib import Path
import re,json,zipfile,hashlib,subprocess
t=Path(__file__).parent; p=t/'proof-source'; pack=p/'.lake/packages'
pkg={'TauCeti':'TauCeti','Mathlib':'mathlib','Aesop':'aesop','Batteries':'batteries','ImportGraph':'importGraph','ProofWidgets':'proofwidgets','Qq':'Qq','Plausible':'plausible','LeanSearchClient':'LeanSearchClient','Cli':'Cli'}
graph={}; seen=set(); order=[]; absent=[]
parser=subprocess.Popen([str(t/'lean-4.36.0-linux/bin/lean'),'--run',str(t/'ImportHeaders.lean')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def deps_of(f):
 parser.stdin.write(str(f)+'\n');parser.stdin.flush()
 q=json.loads(parser.stdout.readline())
 assert q['ok'],f
 return q['imports']
roots=['JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity','JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional','JainFirst.Pairwise.NativeCylindricalBrokenRetained','JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedSignedCompact','JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryDirectionalSignedPhysicalCap','JainFirst.Unconditional.CrossBlock.Mass.Literal','JainFirst.Unconditional.CrossBlock.MatchedChain']
def visit(m):
 if m in seen:return
 seen.add(m)
 prefix=m.split('.',1)[0]; k=Path(*m.split('.'))
 if prefix in {'Lean','Init','Std','Lake'}:return
 if prefix=='JainFirst': root=p
 elif prefix in pkg:root=pack/pkg[prefix]
 else:absent.append(m); return
 f=root/k.with_suffix('.lean')
 if not f.is_file():absent.append(m);return
 deps=deps_of(f)
 graph[m]=deps
 for d in deps:visit(d)
 order.append(m)
for r in roots:visit(r)
parser.stdin.close(); assert parser.wait(timeout=15)==0
assert not absent,absent
with zipfile.ZipFile(t/'selected-broken-weights-evidence-47800117891.zip') as z:
 x=json.loads(z.read('ci-bootstrap/external-artifacts.json'));names=set(z.namelist())
 receipt={n[len('receipts/'):-5] for n in names if n.startswith('receipts/') and n.endswith('.json')}
 print('project modules',sum(m.startswith('JainFirst.') for m in order),'missing receipt',sum(m.startswith('JainFirst.') and m not in receipt for m in order))
ext={m for m in order if not m.startswith('JainFirst.')}
tau={m for m in ext if m.startswith('TauCeti.') or m=='TauCeti'}
outside=ext-tau
def frontier(s):
 return sorted(s-{dep for mod in s for dep in graph[mod] if dep in s})
for name,ss in [('mathlib',outside),('tauceti',tau)]:
 r=frontier(ss);(t/f'{name}-frontier.txt').write_text('\n'.join(r)+'\n')
 print(name,'frontier',len(r),'total',len(ss),'receipt inventory unavailable',len(ss-x.keys()))
(t/'selected-graph-new-closure.json').write_text(json.dumps({'order':order,'imports':graph,'roots':roots,'project':sorted(m for m in order if m.startswith('JainFirst.')),'external':sorted(ext)},indent=2)+'\n')
