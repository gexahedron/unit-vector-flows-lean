import ast,hashlib,json,pathlib,subprocess
repo=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/trine-profile-breaking-20261209/unit-vector-flows-lean')
for name in ['tools/lean/trine_profile_breaking_replay_20261209.py','tools/lean/trine_profile_breaking_pack_20261209.py']:
 p=repo/name;ast.parse(p.read_text());compile(p.read_text(),str(p),'exec')
path=repo/'.github/workflows/trine-profile-breaking-replay-20261209.yml';text=path.read_text();blocks=[];lines=text.splitlines()
for i,line in enumerate(lines):
 if line.strip().startswith('run:'):
  indent=len(line)-len(line.lstrip());part=[];value=line.strip()[4:].strip()
  if value!='|':part=[value]
  else:
   for nxt in lines[i+1:]:
    if nxt.strip() and len(nxt)-len(nxt.lstrip())<=indent:break
    part.append(nxt[indent+2:])
  blocks.append('\n'.join(part)+'\n')
for part in blocks:subprocess.run(['bash','-n'],input=part,text=True,check=True)
assert len(blocks)==6
assert 'timeout-minutes: 330' in text and 'timeout-minutes: 100' in text and 'timeout-minutes: 210' in text and '95m' in text and '200m' in text
assert text.count('if: always()')==2 and 'persist-credentials: false' in text and 'cancel-in-progress: false' in text
report={'decision':'PASS_SOURCE_SYNTAX_AND_SUPERVISOR_BUDGETS','reviewer':'trine_contract_review','workflow_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'python_sources':2,'bash_blocks':len(blocks),'workflow_timeout_margin_minutes':{'job':330,'prepare_outer':100,'prepare_inner':95,'check_outer':210,'check_inner':200},'always_package_and_upload':True,'limits':'Source syntax and explicit timeout structure only; not a hosted replay or compiler acceptance.'}
pathlib.Path('/tmp/independent_trine_workflow_syntax_20261209.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
