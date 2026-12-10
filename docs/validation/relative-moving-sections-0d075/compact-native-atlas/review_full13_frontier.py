#!/usr/bin/env python3
"""Independent source/header/receipt replay; no compiler or cache mutation."""
import collections, hashlib, importlib.util, json, re, resource, subprocess
from pathlib import Path

resource.setrlimit(resource.RLIMIT_AS, (512 * 1024 * 1024, 512 * 1024 * 1024))
OUT = Path('/tmp/jain-0d075/claims-review')
R = Path('/tmp/jain-0d075/frontier13')
REPO = Path('/tmp/jain-0d075/frontier-source/repo')
F = Path('/tmp/jain-0d075/downloads/families17/extracted/evidence')
A = Path('/tmp/jain-0d075/downloads/accepted10/extracted/evidence')
T = Path('/tmp/jain-0d075/homeomorph-two-family-recovered/extracted/evidence')
PROOF = 'dc0622104da5c7c87f05c5b869f4b43d0650fbe2'
MAIN = '66fd24c6e772ed443a11acc99ccca074eee4425a'
OLD = 'd053b6bc5f4c52ee5e78bf4da752a9b1a8f34231'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SUFFIXES = ('.olean.private', '.olean.server', '.ir.sig', '.olean', '.ilean', '.ir')
CONFIG = {
    'lake-manifest.json': '540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10',
    'lakefile.toml': '112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d',
    'lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
}
PINS = {
    R/'source-frontier.json': 'a26d7028757b8fc37bc9000ab3eb78307e1f187d8f24e12cd80a29a3145fcd7f',
    R/'frontier-and-record-review.json': 'f9085aa8583ad15c8fcff835227533c2492fe825d4d2f6a4b722bbe04fe94ca0',
    R/'normalized-original-input-union.json': '22d8abbea0840c912aaab8d3c6f3a0f32f2ac8dadf505b1912c46b56123c5fa7',
    R/'frontier-summary.json': '38606e59d155f3b88dd0d426cb01a2aa1911cb9e1e0a82091bf4f3398b245acb',
    F/'exact-baseline-requirements.json': '95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c',
    F/'original/checkpoint/inventory.json': '5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216',
    F/'executed-helper/stream_json_tables.py': '4161c2ecba5b5a3cdae2d7c71c6bc5c8fc11c4c0ec4bb56d22c36efe8b0caeec',
    OUT/'frontier-input-v2.json': '8cbb8bfca5dd25ac2ffef6aaedb232279c5b37bf7332343dc890a579961728f0',
    OUT/'dependency-transports-independent-physical-review.published.json': '77c70e963749d1c8c38653552935d40464052077c674ccb4962e7e94897eb249',
}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def gitsha(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def hashfile(path):
    before = path.stat()
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            h.update(block)
    after = path.stat()
    require((before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns)==
            (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns), 'File changed: '+str(path))
    return h.hexdigest()

def unique(pairs):
    result = {}
    for key,value in pairs:
        require(key not in result, 'Duplicate JSON key')
        result[key] = value
    return result

def jsread(path):
    return json.loads(path.read_text(), object_pairs_hook=unique)

def canonical(obj):
    return (json.dumps(obj,indent=2,sort_keys=True)+'\n').encode()

for path,pin in PINS.items():
    require(hashfile(path)==pin, 'Pinned input differs: '+str(path))
baseline = jsread(F/'exact-baseline-requirements.json')
author_graph = jsread(R/'source-frontier.json')
author_records = jsread(R/'frontier-and-record-review.json')
input_v2 = jsread(OUT/'frontier-input-v2.json')
prior_physical = jsread(OUT/'dependency-transports-independent-physical-review.published.json')
two = jsread(T/'transfer-requirements.json')
require(gitsha((OUT/'frontier-input-v2.json').read_bytes())=='3bf170495d96fc653dab2a714cad279b46cb7005', 'Current input Git identity')
require(subprocess.check_output(['git','rev-parse','HEAD'],cwd=REPO,text=True).strip()==PROOF, 'Physical source checkout HEAD')

# Independent lexical header reader. Newlines are preserved when removing nested
# comments, so multiline imports cannot be silently merged with body commands.
def header_imports(data):
    text = data.decode('utf8')
    clean = []; depth = 0; i = 0
    while i < len(text):
        if text.startswith('/-',i):
            depth += 1; clean.extend('  '); i += 2
        elif depth and text.startswith('-/',i):
            depth -= 1; clean.extend('  '); i += 2
        elif not depth and text.startswith('--',i):
            end = text.find('\n',i)
            if end < 0: end = len(text)
            clean.extend(' '*(end-i)); i = end
        else:
            clean.append(text[i] if not depth or text[i]=='\n' else ' '); i += 1
    require(depth==0, 'Unclosed source comment')
    found = []
    for line_number,line in enumerate(''.join(clean).splitlines(),1):
        words = line.split()
        if not words or words in (['module'],['prelude']): continue
        public = words[0]=='public'
        if public: words = words[1:]
        if not words or words[0]!='import': break
        words = words[1:]
        all_import = bool(words and words[0]=='all')
        if all_import: words = words[1:]
        require(words and all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",w) for w in words), 'Unsupported import syntax')
        found += [{'module':w,'line':line_number,'public':public,'all':all_import} for w in words]
    return found

def tree(ref):
    raw = subprocess.check_output(['git','ls-tree','-r','-z',ref,'--','JainFirst'],cwd=REPO)
    result = {}
    for row in raw.split(b'\0'):
        if not row: continue
        meta,path = row.split(b'\t',1)
        mode,kind,blob = meta.decode().split()
        require(kind=='blob' and mode=='100644', 'Unexpected project tree entry')
        result[path.decode()] = blob
    return result

trees = {ref:tree(ref) for ref in [OLD,MAIN,PROOF]}
owned = {r['module']:r for r in input_v2['implementation_roots']}
audit = dict(input_v2['audit']); audit['path'] = audit['module'].replace('.','/')+'.lean'
owned[audit['module']] = audit
require(len(owned)==14, 'Owned origin count')
nodes = {}; external = collections.defaultdict(set); core = collections.defaultdict(set)
visiting = set()
def visit(module, parent):
    if not module.startswith('JainFirst.') and module!='JainFirst':
        table = core if module.split('.')[0] in {'Init','Lean','Std'} else external
        table[module].add(parent); return
    require(module not in visiting, 'Project import cycle')
    if module in nodes: return
    visiting.add(module)
    path = module.replace('.','/')+'.lean'; data = (REPO/path).read_bytes()
    digest = sha(data); blob = gitsha(data)
    require(trees[PROOF].get(path)==blob, 'Working source differs from exact candidate: '+module)
    if module in owned:
        row = owned[module]
        require(row['sha256']==digest and row['git_blob']==blob and row['bytes']==len(data), 'Owned source input differs')
        kind = 'owned-audit' if module==audit['module'] else 'owned-implementation'
    else:
        require(trees[OLD].get(path)==blob and trees[MAIN].get(path)==blob, 'Inherited source changed across source references: '+module)
        kind = 'inherited-baseline' if module in baseline['selected_modules'] else 'inherited-additional'
        if kind=='inherited-baseline': require(baseline['selected_modules'][module]['source_sha256']==digest, 'Baseline source differs')
    imports = header_imports(data)
    nodes[module] = {'source_sha256':digest,'source_git_blob':blob,'bytes':len(data),'kind':kind,'imports':imports}
    for row in imports: visit(row['module'],module)
    visiting.remove(module)

for module in sorted(owned): visit(module,'explicit-root')
require(set(nodes)==set(author_graph['project_nodes']), 'Graph node set differs')
changed_owned = []
for module,row in nodes.items():
    old = author_graph['project_nodes'][module]
    require(row['imports']==old['imports'] and row['kind']==old['kind'], 'Actual import graph differs: '+module)
    if row!=old:
        require(module in owned, 'Changed inherited node')
        changed_owned.append(module)
require(len(changed_owned)==4, 'Exactly four known source revisions expected')
require({k:sorted(v) for k,v in external.items()}==author_graph['external_boundaries'], 'External boundary differs')
require({k:sorted(v) for k,v in core.items()}==author_graph['core_boundaries'], 'Core boundary differs')
inherited = {m:n for m,n in nodes.items() if not n['kind'].startswith('owned')}
extras = sorted(m for m in inherited if m not in baseline['selected_modules'])
require(len(nodes)==2270 and len(inherited)==2256 and len(extras)==22 and len(external)==1046, 'Closure counts differ')
for name,pin in CONFIG.items():
    require(hashfile(REPO/name)==pin, 'Physical config differs')
    for ref in [OLD,MAIN,PROOF]: require(sha(subprocess.check_output(['git','show',ref+':'+name],cwd=REPO))==pin, 'Historical config differs')
for path,pin in {'tools/lean/ci.py':'8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be','tools/lean/lean_gate.py':'83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e'}.items():
    for ref in [OLD,MAIN,PROOF]: require(sha(subprocess.check_output(['git','show',ref+':'+path],cwd=REPO))==pin, 'Common checker differs')

# Only this independently reviewed streaming decoder is reused; no author source
# graph or record-reconciliation function is executed by this checker.
spec = importlib.util.spec_from_file_location('bounded_json',F/'executed-helper/stream_json_tables.py')
reader = importlib.util.module_from_spec(spec); spec.loader.exec_module(reader)
wanted_files = set()
for module in extras:
    row = author_records['additional_modules'][module]
    wanted_files.add(row['selected_receipt']); wanted_files.add('build/logs/'+module+'.log')
    wanted_files.update('unit-vector-flows-lean/.lake/build/lib/lean/'+module.replace('.','/')+s for s in SUFFIXES)
inventory,inventory_counts = reader.select_nested_tables(F/'original/checkpoint/inventory.json', {'accepted_modules':set(extras),'files':wanted_files})
require(len(inventory['accepted_modules'])==22 and len(inventory['files'])==176, 'Selected original inventory incomplete')
parts = dict(baseline['expected_artifacts'])
source_hash = {m:r['source_sha256'] for m,r in baseline['selected_modules'].items()}
source_hash.update({m:r['source_sha256'] for m,r in baseline['external_boundaries'].items()})
for module in extras:
    parts[module] = {s:inventory['files']['unit-vector-flows-lean/.lake/build/lib/lean/'+module.replace('.','/')+s]['sha256'] for s in SUFFIXES}
    source_hash[module] = nodes[module]['source_sha256']
for module,row in two['additional_external_boundaries'].items():
    require(module in external and module not in baseline['expected_artifacts'], 'Unexpected added external boundary')
    parts[module]=row['artifacts']; source_hash[module]=row['source_sha256']

def normalized_input(name):
    if '/lib/lean/' in name:
        tail = name.split('/lib/lean/',1)[1]
        suffix = next((s for s in SUFFIXES if tail.endswith(s)),None)
        require(suffix is not None, 'Unexpected artifact suffix')
        return 'artifact:'+tail[:-len(suffix)].replace('/','.')+suffix
    if name.endswith('.lean'):
        if '/.lake/packages/' in name:
            tail=name.split('/.lake/packages/',1)[1].split('/',1)[1]
        elif '/JainFirst/' in name: tail='JainFirst/'+name.split('/JainFirst/',1)[1]
        elif '/src/lean/' in name: tail=name.split('/src/lean/',1)[1]
        else: raise ValueError('Unrecognized original source path')
        return 'source:'+tail[:-5].replace('/','.')
    base=Path(name).name
    require(base in CONFIG, 'Unrecognized original config path')
    return 'config:'+base

union = {}; recipe_modes=collections.Counter(); warning_modes=collections.Counter(); record_lines=[]; additional={}
for module,node in sorted(inherited.items()):
    if module in baseline['selected_modules']:
        selected=baseline['selected_modules'][module]
        receipt_path=A/'inherited'/selected['origin']/'receipts'/(module+'.json')
        log_path=A/'inherited'/selected['origin']/'logs'/(module+'.log')
        receipt_pin=selected['receipt_sha256']
    else:
        accepted=inventory['accepted_modules'][module]
        require(accepted['receipt']==author_records['additional_modules'][module]['selected_receipt'], 'Selected receipt variant differs')
        receipt_path=R/'original-additional/receipts'/(module+'.json')
        log_path=R/'original-additional/logs'/(module+'.log')
        receipt_pin=inventory['files'][accepted['receipt']]['sha256']
    raw=receipt_path.read_bytes(); log=log_path.read_bytes()
    require(sha(raw)==receipt_pin, 'Original receipt digest differs: '+module)
    receipt=json.loads(raw,object_pairs_hook=unique)
    require(receipt['module']==module and receipt['exit_code']==0 and receipt['stable'] is True and receipt['all_six_artifacts'] is True, 'Original record not successful')
    require(receipt['source_and_imports_before']==receipt['source_and_imports_after'], 'Original inputs unstable')
    require(receipt['compilerDistribution']=={'release':'v4.36.0','lean_binary_sha256':COMPILER}, 'Original compiler differs')
    require(receipt['packageOptions']==[] and receipt['packageConfiguration']=={}, 'Original package options differ')
    require(sha(log)==receipt['log_sha256'], 'Original compiler log differs')
    observed={}
    for path,h in receipt['source_and_imports_before'].items():
        key=normalized_input(path); require(key not in observed,'Duplicate normalized input'); observed[key]=h
        require(key not in union or union[key]==h, 'Conflicting original input union'); union[key]=h
    headers={r['module'] for r in node['imports'] if r['module'] not in core}
    recorded={k.removeprefix('source:') for k in observed if k.startswith('source:')}-{module}
    require(headers==recorded, 'Actual source headers differ from original recorded imports: '+module)
    expected={'source:'+module:node['source_sha256'], **{'config:'+k:v for k,v in CONFIG.items()}}
    for imported in headers:
        require(imported in parts and imported in source_hash, 'Unqualified source import boundary')
        expected['source:'+imported]=source_hash[imported]
        expected.update({'artifact:'+imported+s:parts[imported][s] for s in SUFFIXES})
    require(expected==observed, 'Original input set or bytes differ: '+module)
    outputs={}; output_roots=set(); output_paths={}
    for path,h in receipt['artifacts'].items():
        ending=next((s for s in SUFFIXES if path.endswith('/'+module.replace('.','/')+s)),None)
        require(ending is not None and ending not in outputs, 'Ambiguous original output family')
        outputs[ending]=h;output_paths[ending]=path;output_roots.add(path[:-len(module.replace('.','/')+ending)])
    require(outputs==parts[module] and len(output_roots)==1, 'Original six-part output family differs')
    command=receipt['command']; extra=['-DwarningAsError=true'] if receipt['warningAsError'] else []
    require(command[0].endswith('/lean-4.36.0-linux/bin/lean') and command[1]=='-j1' and command[2] in ['-M4096','-M6144','-M10000'], 'Unexpected original compiler recipe')
    require(command[3:]==extra+['-o',output_paths['.olean'],'-i',output_paths['.ilean'],receipt['cwd']+'/'+module.replace('.','/')+'.lean'], 'Original output/source recipe mismatch')
    recipe_modes[command[2]]+=1;warning_modes[str(receipt['warningAsError']).lower()]+=1
    if module in extras:
        selected=inventory['files'][inventory['accepted_modules'][module]['receipt']]
        require(selected=={'bytes':len(raw),'sha256':receipt_pin}, 'Original receipt size differs')
        require(inventory['files']['build/logs/'+module+'.log']=={'bytes':len(log),'sha256':sha(log)}, 'Original selected log differs')
        if module in prior_physical['reviewed_modules']:
            prior=prior_physical['reviewed_modules'][module]
            require(prior['parts']==outputs and prior['receipt_sha256']==receipt_pin and prior['source_sha256']==node['source_sha256'] and prior['log_sha256']==sha(log), 'Previously verified physical family is a different variant')
        additional[module]={'source_git_blob':node['source_git_blob'],'source_sha256':node['source_sha256'],'receipt_sha256':receipt_pin,'log_sha256':sha(log),'six_output_hashes':outputs,'header_imports':sorted(headers),'input_count':len(observed),'warningAsError':receipt['warningAsError'],'physical_status':'matches-independently-verified-19-family-transport' if module in prior_physical['reviewed_modules'] else 'original-body-recovery-pending'}
    record_lines.append({'module':module,'receipt_sha256':receipt_pin,'log_sha256':sha(log),'source_sha256':node['source_sha256'],'input_count':len(observed)})

require(len(union)==23075 and union==jsread(R/'normalized-original-input-union.json'), 'Complete normalized input union differs')
require(sha(canonical(union))==PINS[R/'normalized-original-input-union.json'], 'Canonical original union digest differs')
missing=sorted(m for m in extras if m not in prior_physical['reviewed_modules'])
require(missing==sorted(author_records['missing_physical_families']) and len(missing)==3, 'Physical availability boundary differs')
require(len(set(extras)&set(prior_physical['reviewed_modules']))==19,'Reviewed physical subset differs')
require(len(set(external)-set(baseline['expected_artifacts']))==2, 'Additional external boundary count')
result={
 'schema':'jain-0d075-independent-full13-frontier-original-record-review/v1',
 'status':'PASS for exact current source/header/original-record closure; consumer physical admission and fresh proof/audit pending',
 'proof_commit':PROOF,'proof_input_git_blob':'3bf170495d96fc653dab2a714cad279b46cb7005',
 'source_preservation_references':[OLD,MAIN,PROOF],
 'baseline_requirements_sha256':PINS[F/'exact-baseline-requirements.json'],
 'compiler_record_sha256':COMPILER,
 'current_source_counts':{'owned_implementations':13,'owned_audit':1,'inherited_project':2256,'baseline_project':2234,'additional_project':22,'total_project_sources':2270,'direct_external_boundaries':1046,'additional_direct_external_boundaries':2,'explicit_core_boundaries':sorted(core)},
 'source_graph_comparison':{'actual_files_rehashed':len(nodes),'actual_git_tree_identities_checked':len(nodes),'inherited_unchanged_across_all_three_references':len(inherited),'four_body_only_binder_revisions':sorted(changed_owned),'import_rows_and_boundary_consumers_equal_original_graph':True},
 'original_records':{'receipt_log_pairs':len(record_lines),'all_actual_header_sets_equal_recorded_inputs':True,'all_six_output_families_equal_selected_variants':True,'normalized_input_union_count':len(union),'normalized_input_union_sha256':sha(canonical(union)),'receipt_summary_sha256':sha(canonical(record_lines)),'warningAsError_counts':dict(warning_modes),'original_memory_flag_counts':dict(recipe_modes),'recipe_shape_checked':True},
 'selected_historical_inventory':{'sha256':PINS[F/'original/checkpoint/inventory.json'],'complete_stream_table_counts':inventory_counts,'selected_modules':22,'selected_member_bindings':176},
 'additional_modules':additional,'additional_external_boundaries':two['additional_external_boundaries'],
 'physical_prior_review':{'git_blob':'1b546d2037bb0cdf7b0b64f1b69399b37bbe7173','sha256':PINS[OUT/'dependency-transports-independent-physical-review.published.json'],'same_variants':19,'parts':114},
 'physical_project_families_pending':missing,
 'source_compilation':{'new_compiler_invocations':0,'cache_or_namespace_mutations':0,'common_checker_unchanged':True,'audit_execution_claim':False,'action_status':'Open'},
 'scope_limits':[
  '1046 is the direct project-to-external import boundary, not the full external transitive source closure.',
  'The complete original source/compiler/import graph is closed without variants or conflicting recorded input hashes. This is provenance qualification, not mathematical acceptance of the new roots.',
  'The earlier independently verified 19-family transport has exactly the required variants; its unchanged report is reused, rather than asserting a new physical rehash in this replay.',
  'The three named additional project families, baseline project bodies, all consuming external bodies including the two added TauCeti families, and the toolchain core must still be physically checked in the actual consumer namespace.',
  'All 13 implementation roots and the exhaustive audit must compile fresh using the unchanged strict checker. New research Fredholm modules remain outside this 13-origin scope.'
 ],
 'reviewed_author_summary':{'git_blob':'529b0901ec17b2e878569ec959ac74da275f982f','sha256':PINS[R/'frontier-summary.json']},
 'replay_inputs':{str(p):h for p,h in PINS.items()},
 'independent_script_sha256':hashfile(Path(__file__)),
 'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
}
(OUT/'full13-frontier-independent-review.json').write_bytes(canonical(result))
(OUT/'full13-original-receipt-summary.json').write_bytes(canonical(record_lines))
print(json.dumps({'status':result['status'],'counts':result['current_source_counts'],'records':result['original_records'],'physical_pending':missing,'report_sha256':hashfile(OUT/'full13-frontier-independent-review.json'),'report_bytes':(OUT/'full13-frontier-independent-review.json').stat().st_size,'peak_rss_kib':result['peak_rss_kib']}))
