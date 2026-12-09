#!/usr/bin/env python3
"""Freeze completed compiler diagnostics without copying binary artifacts."""
import collections,fcntl,gzip,hashlib,json,pathlib,shutil,subprocess,sys,time
B=pathlib.Path('/home/agent/jain-1d3d/build')
R=pathlib.Path('/home/agent/jain-1d3d/main-repo')
D=pathlib.Path(sys.argv[1])
BASE=R/'docs/validation/continuation-actual-index-1d3d/checkpoint-2'

def sha_bytes(v): return hashlib.sha256(v).hexdigest()
def sha(p): return sha_bytes(p.read_bytes())
def save(p,v):
 p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def copy(p,rel):
 out=D/rel; out.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(p,out)
def compressed(p,raw):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('wb') as f:
  with gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as z: z.write(raw)

with (B/'compile.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 assert not D.exists(), 'Refusing to overwrite an existing checkpoint'
 D.mkdir(parents=True)
 qraw=(B/'qualification.json').read_bytes(); q=json.loads(qraw)
 oldraw=gzip.decompress((BASE/'qualification.json.gz').read_bytes()); old=json.loads(oldraw)
 patch={}
 for k in sorted(set(old)|set(q)):
  if k not in q: patch[k]={'operation':'remove'}
  elif k not in old: patch[k]={'operation':'replace','value':q[k]}
  elif q[k]!=old[k]:
   if isinstance(q[k],dict) and isinstance(old[k],dict):
    patch[k]={'operation':'map-patch','removed':sorted(set(old[k])-set(q[k])),
              'set':{s:v for s,v in q[k].items() if s not in old[k] or old[k][s]!=v}}
   else: patch[k]={'operation':'replace','value':q[k]}
 rebuilt=json.loads(oldraw)
 for k,row in patch.items():
  if row['operation']=='remove': del rebuilt[k]
  elif row['operation']=='replace': rebuilt[k]=row['value']
  else:
   for s in row['removed']: del rebuilt[k][s]
   rebuilt[k].update(row['set'])
 assert (json.dumps(rebuilt,indent=2,sort_keys=True)+'\n').encode()==qraw
 delta={'schema':'jain-qualification-top-level-map-delta/v1',
        'base':'../checkpoint-2/qualification.json.gz',
        'base_compressed_sha256':sha(BASE/'qualification.json.gz'),
        'base_uncompressed_sha256':sha_bytes(oldraw),
        'result_uncompressed_sha256':sha_bytes(qraw),'patch':patch}
 compressed(D/'qualification-delta.json.gz',(json.dumps(delta,indent=2,sort_keys=True)+'\n').encode())
 compressed(D/'runtime-qualification.json.gz',(B/'runtime-qualification.json').read_bytes())
 copied_receipts=[]
 for p in sorted((B/'receipts').glob('*.json')):
  row=json.loads(p.read_bytes()); copy(p,'receipts/'+p.name)
  log=B/'logs'/(row['module']+'.log')
  if row.get('log_sha256'):
   assert log.is_file() and sha(log)==row['log_sha256'],row['module']
   copy(log,'logs/'+log.name)
  src=R/pathlib.Path(*row['module'].split('.')).with_suffix('.lean')
  item={k:row[k] for k in ['module','status','source_sha256','exit_code','elapsed_seconds','inputs_stable','log_sha256','blocked'] if k in row}
  if src.is_file():
   item['source_at_snapshot_sha256']=sha(src)
   item['source_matches_compiled_receipt']=row.get('source_sha256')==item['source_at_snapshot_sha256']
  copied_receipts.append(item)
 if (B/'history').exists():
  for p in sorted((B/'history').rglob('*')):
   if p.is_file(): copy(p,str(p.relative_to(B)))
 for n in ['qualified_build.py','dependency_scout.py','snapshot_checkpoint.py']:
  copy(B/n,'tooling/'+n)
 for p in B.iterdir():
  if p.is_file() and (p.name in ['active.json','latest.json','paused.json','build-summary.json','memory-overrides.json','retry-and-full-audit-roots.json','resource-retry-memory.json','resource-retry-pause.json'] or (p.suffix=='.log' and (p.name.startswith('build-') or p.name.startswith('prepare')))):
   copy(p,'driver/'+p.name)
 manifest=R/'ci/lean/contributions/continuation-actual-index-20261209-1d3d.json'
 copy(manifest,'source/contribution-manifest.json')
 owns=R/'JainFirst/Unconditional/ContinuationActualIndexAttachment'
 owned_hashes={p.stem:sha(p) for p in sorted(owns.glob('*.lean'))}
 save(D/'source/owned-source-hashes.json',owned_hashes)
 count=collections.Counter(x['status'] for x in copied_receipts)
 owned=[x for x in copied_receipts if '.ContinuationActualIndexAttachment.' in x['module']]
 current_owned_passes=[x['module'] for x in owned if x['status']=='passed' and x['source_matches_compiled_receipt']]
 failures=[x for x in copied_receipts if x['status']=='failed']
 current_failures=[x for x in failures if x['source_matches_compiled_receipt']]
 paused=json.loads((B/'paused.json').read_bytes()) if (B/'paused.json').exists() else None
 progress={'schema':'jain-1d3d-build-progress/v2','created_unix':time.time(),
  'acceptance':'none; strict per-module compiler diagnostics only; complete scoped fresh audit and original-contract review are pending',
  'worker_state':'paused at clean module boundary; exclusive compiler lock acquired for snapshot',
  'paused':paused,'local_git_commit_at_snapshot':subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip(),
  'compiler_sha256':q['compiler_sha256'],'qualification_uncompressed_sha256':sha_bytes(qraw),
  'qualified_project_modules':q['qualified_project_count'],'qualified_external_modules':q['external_count'],
  'runtime_qualification_uncompressed_sha256':sha(B/'runtime-qualification.json'),
  'receipt_status_counts':dict(count),'owned_module_diagnostics':owned,
  'current_source_owned_diagnostic_passes':current_owned_passes,
  'current_source_failures':current_failures,'historical_latest_failures':failures,
  'all_module_diagnostics':copied_receipts,'owned_source_count_including_audit':len(owned_hashes),
  'producer_workflow':q['producer_workflow'],'producer_proof_commit':q['producer_proof_commit']}
 save(D/'progress-summary.json',progress)
 (D/'README.md').write_text(f'''# Local compiler checkpoint 3\n\nThis snapshot records dependency qualification and strict per-module compiler diagnostics. It does not mark the cylindrical comparison action complete. The complete scoped fresh audit and independent original-contract acceptance remain pending.\n\nThe snapshot was taken with the single compiler worker paused at a clean module boundary and its exclusive lock held. There are {count.get('passed',0)} passing compiler receipts, {count.get('failed',0)} latest failed receipts, and {count.get('blocked-by-failed-dependency',0)} blocked receipts from an earlier pass. {len(current_owned_passes)} current-source owned modules have passed strict compilation; a full owned-root audit has not passed. The two latest owned failures concern sources which their authors have corrected since those receipts; their original diagnostics and source hashes are retained. The next run will retry those current sources.\n\n`progress-summary.json` distinguishes each compiled source hash from the source bytes present at this snapshot. `receipts/` records the compiler, exact command, direct imported artifact identities, source and output hashes, exit status, stability check, and diagnostic log hash. `history/` retains superseded resource aborts and proof diagnostics. No binary artifacts are copied here.\n\n## Qualification reconstruction\n\nStart with `../checkpoint-2/qualification.json.gz`; verify both its compressed and decompressed hashes from `qualification-delta.json.gz`. Apply that delta's top-level operations: `remove` deletes a key; `replace` assigns the supplied value; `map-patch` removes the listed dictionary members and then assigns every member in `set`. Serialize with Python `json.dumps(value, indent=2, sort_keys=True) + "\\n"`; its SHA-256 must equal `result_uncompressed_sha256`. This construction was checked byte-for-byte before writing the snapshot. The current qualification has {q['qualified_project_count']} project modules and {q['external_count']} external modules.\n\n`runtime-qualification.json.gz` records a fresh check of all 18,209 present files/symlinks in the pinned official Lean release against the original authenticated archive inventory; the 52 listed omitted files are static archives/objects, auxiliary executables, or the unused makefile. This closes the earlier diagnostic-tooling question about builtin Lean/Std/Init and dynamic-runtime artifact identity.\n\n`tooling/` contains the exact local diagnostic driver and source-header parser, including stricter receipt reuse checks. The driver's file-hash memoization data is deliberately absent: it is acceleration state, not acceptance evidence. The preserved scripts contain environment-specific paths. `source/` identifies all current owned sources and the contribution manifest at snapshot time. `manifest.json` binds every included file by hash and size.\n''')
 files={str(p.relative_to(D)):{'bytes':p.stat().st_size,'sha256':sha(p)} for p in sorted(D.rglob('*')) if p.is_file()}
 save(D/'manifest.json',{'schema':'jain-1d3d-metadata-snapshot/v1','acceptance':'none','files':files})
 print(json.dumps({'snapshot':str(D),'files':len(files)+1,'bytes':sum(x['bytes'] for x in files.values()),'passes':count.get('passed',0),'owned_current_passes':len(current_owned_passes),'current_failures':len(current_failures),'delta_bytes':(D/'qualification-delta.json.gz').stat().st_size},indent=2))
