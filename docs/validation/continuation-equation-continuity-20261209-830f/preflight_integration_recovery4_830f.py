#!/usr/bin/env python3
"""Reconstruct prospective integration identity after a workspace reset. No Lean."""
import argparse, gzip, hashlib, importlib.util, json, os, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode = True

def sha(b): return hashlib.sha256(b).hexdigest()
def canon(v): return json.dumps(v, sort_keys=True, separators=(',', ':')).encode()
def rcanon(v): return json.dumps(v, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def unpack(v):
    v=v.get('structuredContent',v)
    return json.loads(v['content']) if isinstance(v.get('content'),str) else v
def descriptor(p):
    b=p.read_bytes();return {'path':str(p),'sha256':sha(b),'bytes':len(b)}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--main',required=True);ap.add_argument('--directory',type=Path,required=True)
    ap.add_argument('--support-references',type=Path,required=True);a=ap.parse_args()
    root=Path('/home/agent/jain-830f');repo=root/'repo';review=root/'review';dest=a.directory
    H='ce64be11f681e2d7f4a14d503af8c8fc723df174';C='6f8e253b4d31f85943402b7810f9375e7a2dea9f';run=48302958398
    env=dict(os.environ,GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0')
    def git(*args,check=True):
        p=subprocess.run(['git','--no-optional-locks',*args],cwd=repo,env=env,capture_output=True)
        if check: assert p.returncode==0,(args,p.stderr.decode())
        return p
    def gb(*args):return git(*args).stdout
    def tree(ref):
        out={}
        for line in gb('ls-tree','-r','-z',ref).split(b'\0'):
            if line:
                h,p=line.split(b'\t',1);mode,kind,oid=h.decode().split();out[p.decode()]={'mode':mode,'type':kind,'oid':oid}
        return out
    old_head,old_status=gb('rev-parse','HEAD'),gb('status','--porcelain=v1','-z')
    inputs={k:unpack(json.loads((dest/(k+'-api-response.json')).read_bytes())) for k in ['main_ref','main_commit','compare']}
    assert inputs['main_ref']['object']['sha']==inputs['main_commit']['sha']==a.main
    assert inputs['main_commit']['tree']['sha']==gb('rev-parse',a.main+'^{tree}').decode().strip()
    base=inputs['compare']['merge_base_commit']['sha'];cmd=['merge-tree','--write-tree','--merge-base='+base,a.main,H]
    merged=git(*cmd,check=False);(dest/'merge-tree.stdout').write_bytes(merged.stdout);(dest/'merge-tree.stderr').write_bytes(merged.stderr)
    assert merged.returncode==0, 'Prospective merge conflicts: '+merged.stdout.decode()
    M=merged.stdout.decode().splitlines()[0];ct,mt=tree(C),tree(M)
    host=root/f'hosted/run-{run}';api=json.loads((host/'git-bindings.json').read_bytes())
    assert api['commit']==C and api['parents'][1]==H and api['tree']==gb('rev-parse',C+'^{tree}').decode().strip()
    manifest=json.loads((host/'manifest.json').read_bytes());owned=set(manifest['owned_roots'])
    inv=json.loads((review/'checkpoint20-source-inventory-830f.json').read_bytes())
    expected_graph=json.loads((review/'checkpoint20-import-graph-830f.json').read_bytes())
    expected_raw=json.loads((review/'checkpoint20-raw-import-header-inventory-830f.json').read_bytes())
    parser_path=repo/'tools/lean/disc_scale_frames_cache_export_2b0b.py';sys.path.insert(0,str(parser_path.parent))
    spec=importlib.util.spec_from_file_location('prospective_parser_830f',parser_path);parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
    rows=[];raw={};graph={};actual={}
    for module,want in sorted(inv.items()):
        path=module.replace('.','/')+'.lean';source=(host/'unpacked/source' if module in owned else repo)/path;b=source.read_bytes()
        assert sha(b)==want and blob(b)==ct[path]['oid'], 'Checked-source binding mismatch: '+path
        imports=parser.project_imports(b.decode());raw[module]=imports;graph[module]=sorted(set(imports));actual[module]=sha(b)
        rows.append({'module':module,'path':path,'owned':module in owned,'source_sha256':sha(b),'checked':ct[path],
                     'prospective':mt.get(path),'identical':ct[path]==mt.get(path)})
    assert len(rows)==3144 and len(owned)==57 and raw==expected_raw and graph==expected_graph and actual==inv
    assert all(v in inv for vs in graph.values() for v in vs)
    refs=json.loads(a.support_references.read_bytes())
    rec=review/'checkpoint20-independent-source-import-reconstruction-830f.json'
    if not rec.exists():rec=review/'checkpoint20-source-import-reconstruction-replay4-830f.json'
    reconstruction=json.loads(rec.read_bytes())
    paths=set(reconstruction['protected_bindings'])-{'blueprint/milestones.json'}
    paths.add('paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex')
    for key in ['sources','additional_reviewed_policy_files','current_contract_documents','referenced_review_documents']:
        paths.update(refs.get(key,{}))
    paths.update(p.removeprefix('repo/') for p in refs['reviews'])
    controls=[]
    for path in sorted(paths):
        b=(repo/path).read_bytes();assert blob(b)==ct[path]['oid'],'Checked control drift: '+path
        controls.append({'path':path,'sha256':sha(b),'checked':ct[path],'prospective':mt.get(path),'identical':ct[path]==mt.get(path)})
    def record_index(v,wanted):
        out={}
        def visit(x):
            if isinstance(x,dict):
                if x.get('id') in wanted:
                    assert x['id'] not in out;out[x['id']]=x
                for y in x.values():visit(y)
            elif isinstance(x,list):
                for y in x:visit(y)
        visit(v);return out
    action_path='JainFirst/Unconditional/ContinuationEquationContinuity/original-action.json';action=json.loads((repo/action_path).read_bytes())
    desired=dict(refs['reviewed_blueprint_records']);desired[action['id']]={'canonical_record_sha256':sha(rcanon(action)),'review':'immutable original-action.json'}
    checked_bp=gb('show',C+':blueprint/milestones.json');future_bp=gb('show',M+':blueprint/milestones.json')
    assert blob(checked_bp)==ct['blueprint/milestones.json']['oid'] and blob(future_bp)==mt['blueprint/milestones.json']['oid']
    old,new=record_index(json.loads(checked_bp),set(desired)),record_index(json.loads(future_bp),set(desired));assert set(old)==set(new)==set(desired)
    br=[]
    for ident,want in sorted(desired.items()):
        assert sha(rcanon(old[ident]))==want['canonical_record_sha256']
        row={'id':ident,'checked_sha256':sha(rcanon(old[ident])),'prospective_sha256':sha(rcanon(new[ident])),
             'equal':old[ident]==new[ident],'changed_fields':sorted(k for k in set(old[ident])|set(new[ident]) if old[ident].get(k)!=new[ident].get(k))}
        if not row['equal']:row.update(checked_record=old[ident],prospective_record=new[ident])
        br.append(row)
    for label,b in [('checked',checked_bp),('prospective',future_bp)]: (dest/(label+'-blueprint-milestones.json')).write_bytes(b)
    all_paths={x['path'] for x in rows};diff=[]
    for path in sorted(set(ct)|set(mt)):
        if ct.get(path)==mt.get(path):continue
        if path in all_paths or path in paths:kind='proof-relevant-input'
        elif path=='blueprint/milestones.json':kind='blueprint-metadata; exact15records-compared-separately'
        elif path.endswith('.lean'):kind='Lean-source-outside-3144-module-transitive-source-closure'
        elif path.startswith('ci/lean/contributions/'):kind='other-contribution-registration'
        elif path.startswith('tools/lean/'):kind='other-contribution-tool-outside-frozen-gates'
        else:kind='metadata-or-evidence-outside-proof-source-closure'
        diff.append({'path':path,'checked':ct.get(path),'prospective':mt.get(path),'classification':kind})
    assert gb('rev-parse','HEAD')==old_head and gb('status','--porcelain=v1','-z')==old_status
    rowbytes=(json.dumps(rows,sort_keys=True,indent=2)+'\n').encode();z=gzip.compress(rowbytes,mtime=0);zp=dest/'all-project-source-rows.json.gz';zp.write_bytes(z)
    source_changes=[x for x in rows if not x['identical']];control_changes=[x for x in controls if not x['identical']];record_changes=[x for x in br if not x['equal']]
    report={'schema':'independent-checked-to-prospective-integration-recovery4-830f/v1','reviewer':'cache_scout','run_id':run,
      'expected_head':H,'checked_commit':C,'checked_tree':api['tree'],'frozen_main':a.main,'main_tree':inputs['main_commit']['tree']['sha'],
      'common_base':base,'common_base_provenance':'Independent exact-ref GitHub compare; explicit base avoids shallow-history artifacts',
      'merge_command':['git',*cmd],'merge_exit':merged.returncode,'prospective_tree':M,'conflicts':[],
      'source_count':3144,'owned_source_count':57,'source_inventory_sha256':sha(canon(actual)),'normalized_graph_sha256':sha(canon(graph)),
      'raw_header_graph_sha256':sha(canon(raw)),'graph_edges':sum(map(len,graph.values())),'raw_imports':sum(map(len,raw.values())),
      'all_prospective_project_source_bytes_identical':not source_changes,'prospective_import_graph_identity':not source_changes,
      'source_rows':{**descriptor(zp),'uncompressed_sha256':sha(rowbytes)},'source_changes':source_changes,
      'protected_inputs':controls,'protected_input_changes':control_changes,
      'blueprint':{'checked_sha256':sha(checked_bp),'prospective_sha256':sha(future_bp),'whole_file_equal':checked_bp==future_bp,'records':br,'record_changes':record_changes},
      'all_nonidentical_leaves':diff,'nonidentical_leaf_count':len(diff),'script':descriptor(Path(__file__)),'support_reference_inventory':descriptor(a.support_references),
      'source_reconstruction':descriptor(rec),'parser':{**descriptor(parser_path),'compiler_derived':False},
      'independent_api_inputs':[descriptor(dest/(k+'-api-response.json')) for k in ['main_ref','main_commit','compare']],
      'original_verifier_report':descriptor(review/f'verified-run-{run}/review.json'),'worktree_and_head_unchanged':True,
      'qualification':'New explicit reconstruction after fourth workspace reset, not a byte recovery claim for the historical34094 preflight. All current sources are rebound to the original green C and the actual new prospective tree.',
      'limitations':['Source-parser graph, not compiler --src-deps.','No compiler execution or fresh external/inherited binary rehash. Exact toolchain/package pins and original strict receipts are preserved.','Latest main may advance; repeat exact final integration check.','No remote refs, main/status updates, proof modifications or mathematical acceptance.']}
    out=review/('checkpoint20-integration-preflight-'+a.main[:5]+'-reconstructed4-830f.json');out.write_text(json.dumps(report,sort_keys=True,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps({**descriptor(out),'prospective_tree':M,'sources':3144,'controls':len(controls),'source_changes':len(source_changes),'control_changes':len(control_changes),'record_changes':len(record_changes),'all_leaf_changes':len(diff)},sort_keys=True))
    if source_changes or control_changes or record_changes:raise SystemExit(3)

if __name__=='__main__':main()
