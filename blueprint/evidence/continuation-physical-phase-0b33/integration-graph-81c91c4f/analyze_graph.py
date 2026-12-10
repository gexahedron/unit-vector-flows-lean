"""Read-only source graph analysis; no compiler or artifact namespace writes."""
from pathlib import Path
import collections, hashlib, json, re, subprocess

ROOT = Path(__file__).parent
VIEW = ROOT / 'source'
PIN = 'ecde03ad67782ded89a392540893baf809af5058'
MAIN = '0909d32dacf62934dedf0df23351a2467ad19062'
PREDECESSOR = 'ce64be11f681e2d7f4a14d503af8c8fc723df174'
PRIMARY = 'c832ba9a14011effd02779a294a3dbb5f1036d96'
META = 'blueprint/evidence/continuation-physical-phase-20261209-0b33/integration-main-0909d32d-generic/contribution.json'
PRED_PREFIX = 'JainFirst.Unconditional.ContinuationEquationContinuity.'
OWN_PREFIX = 'JainFirst.Unconditional.ContinuationPhysicalPhase.'
BAD = 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.Main'

def git(*args):
    return subprocess.check_output(['git', '-C', str(VIEW), *args])

def tree(pin, prefix='JainFirst'):
    result = {}
    for raw in git('ls-tree', '-r', '-z', pin, '--', prefix).split(b'\0'):
        if raw:
            info, path = raw.split(b'\t', 1)
            mode, kind, oid = info.decode().split()
            if kind == 'blob': result[path.decode()] = oid
    return result

def modpath(module): return module.replace('.', '/') + '.lean'
def module(path): return path[:-5].replace('/', '.')
def blob(data): return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
def sha(data): return hashlib.sha256(data).hexdigest()

def uncomment(text):
    out = []; i = 0; depth = 0; string = False
    while i < len(text):
        c = text[i]
        if depth:
            if text.startswith('/-', i): depth += 1; out.extend('  '); i += 2
            elif text.startswith('-/', i): depth -= 1; out.extend('  '); i += 2
            else: out.append('\n' if c == '\n' else ' '); i += 1
        elif string:
            if c == '\\' and i + 1 < len(text): out.extend('  '); i += 2
            elif c == '"': string = False; out.append(' '); i += 1
            else: out.append('\n' if c == '\n' else ' '); i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end < 0: out.extend(' ' * (len(text)-i)); i = len(text)
            else: out.extend(' ' * (end-i)); i = end
        elif text.startswith('/-', i): depth = 1; out.extend('  '); i += 2
        elif c == '"': string = True; out.append(' '); i += 1
        else: out.append(c); i += 1
    assert depth == 0, 'unclosed source comment'
    return ''.join(out)

source_tree = tree(PIN)
main_tree = tree(MAIN)
pred_tree = tree(PREDECESSOR, PRED_PREFIX[:-1].replace('.', '/'))
primary_tree = tree(PRIMARY, OWN_PREFIX[:-1].replace('.', '/'))
assert len(pred_tree) == 59 and len(primary_tree) == 36
assert all(source_tree.get(p) == b for p,b in pred_tree.items())
assert all(source_tree.get(p) == b for p,b in primary_tree.items())
main_lean_changes = [p for p,b in main_tree.items() if p.endswith('.lean') and source_tree.get(p) != b]
assert not main_lean_changes, main_lean_changes
manifest = json.loads((VIEW / META).read_text())
assert len(manifest['roots']) == 34 and len(manifest['audits']) == 1
owners = set(manifest['roots']); integration_audits = set(manifest['audits'])
pred_all = {module(p) for p in pred_tree if p.endswith('.lean')}
pred_audits = {m for m in pred_all if m.rsplit('.',1)[1] == 'Audit'}
pred_owners = pred_all - pred_audits
assert len(pred_all) == 57 and len(pred_owners) == 56 and len(pred_audits) == 1
primary_audits = {OWN_PREFIX + 'Audit', OWN_PREFIX + 'NativeCoreAudit'}
imports = {}; project = {}; rows = {}
def read(module_name):
    if module_name in imports: return
    path = modpath(module_name); data = (VIEW/path).read_bytes()
    assert source_tree[path] == blob(data), ('source differs from pinned tree', path)
    cleaned = uncomment(data.decode())
    names = []
    for line in cleaned.splitlines():
        match = re.match(r'^\s*(?:(?:public|meta)\s+)*import\s+(.*)$', line)
        if match:
            terms = match.group(1).split()
            if terms and terms[0] == 'all': terms = terms[1:]
            for term in terms:
                assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_\.]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', term), ('unparsed import token', module_name, term)
                if term not in names: names.append(term)
    imports[module_name] = names
    project[module_name] = [m for m in names if m.startswith('JainFirst.')]
    rows[module_name] = {'module':module_name, 'git_blob':blob(data), 'source_sha256':sha(data), 'project_imports':project[module_name]}

def closure(roots):
    seen = set(); active = set(); order = []
    def visit(m):
        if m in seen: return
        assert m not in active, ('cycle',m)
        active.add(m); read(m)
        for dep in project[m]: visit(dep)
        active.remove(m); seen.add(m); order.append(m)
    for m in roots: visit(m)
    return order

def path_to(roots, target):
    queue = collections.deque((m,[m]) for m in roots); visited=set()
    while queue:
        m,path=queue.popleft()
        if m in visited: continue
        visited.add(m)
        if m==target:return path
        read(m)
        queue.extend((n,path+[n]) for n in project[m])
    return None

def classify(m):
    if m in owners:return 'owned_implementation'
    if m in integration_audits:return 'integration_audit'
    if m in pred_owners:return 'predecessor_implementation'
    if m in pred_audits:return 'predecessor_audit'
    if m in primary_audits:return 'primary_audit'
    p=modpath(m)
    if p in main_tree and main_tree[p]==source_tree[p]:return 'original_main'
    return 'unclassified'

roots=manifest['roots']+manifest['audits']
order=closure(roots)
classified=collections.Counter(classify(m) for m in order)
assert not classified.get('unclassified'), [m for m in order if classify(m)=='unclassified']
primary_roots=[m for m in manifest['roots'] if m!=OWN_PREFIX+'EquationPredecessor']+sorted(primary_audits)
primary_order=closure(primary_roots)
branches={
 'EquationPredecessor':OWN_PREFIX+'EquationPredecessor',
 'Retained':PRED_PREFIX+'Retained',
 'BstarTracesPaper':'JainFirst.Unconditional.ContinuationBreakingTraces.Paper',
}
branch_summary={}
for name,m in branches.items():
    group=closure([m]);branch_summary[name]={'root':m,'project_modules':len(group),'readback_main_present':BAD in group,'path_to_readback_main':path_to([m],BAD)}
summary={
 'source_view_commit':PIN,'source_tree':git('rev-parse',PIN+'^{tree}').decode().strip(),
 'JainFirst_tree':git('rev-parse',PIN+':JainFirst').decode().strip(),
 'main_commit':MAIN,'predecessor_commit':PREDECESSOR,'primary_commit':PRIMARY,
 'contribution_path':META,'contribution_sha256':sha((VIEW/META).read_bytes()),
 'implementation_roots':len(manifest['roots']),'audit_roots':len(manifest['audits']),
 'actual_project_closure_modules':len(order),'classification':dict(classified),
 'readback_main_present':BAD in order,'shortest_path_to_readback_main':path_to(roots,BAD),
 'branch_closures':branch_summary,
 'primary_33_plus_2_audits_in_same_main_view':len(primary_order),
 'added_vs_primary_graph':sorted(set(order)-set(primary_order)),
 'removed_primary_audits_or_modules':sorted(set(primary_order)-set(order)),
 'predecessor_namespace_files_verified':len(pred_tree),'predecessor_module_universe':len(pred_all),'predecessor_implementation_universe':len(pred_owners),
 'predecessor_implementations_reachable':len(set(order)&pred_owners),
 'predecessor_implementations_not_reachable':sorted(pred_owners-set(order)),
 'primary_namespace_files_verified':len(primary_tree),'all_main_Lean_files_preserved':True,
 'source_files_verified':len(rows),'compiler_invoked':False,'compiled_artifacts_copied_or_admitted':False,
 'acceptance':'Source-graph and exact-source binding analysis only; no compiler, artifact qualification, or proof acceptance.'
}
(ROOT/'graph-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
(ROOT/'graph-inventory.json').write_text(json.dumps({'order':order,'modules':[dict(rows[m],classification=classify(m)) for m in sorted(rows)]},indent=2)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k not in ('added_vs_primary_graph','predecessor_implementations_not_reachable')},indent=2))
print('added_vs_primary_count',len(summary['added_vs_primary_graph']))
