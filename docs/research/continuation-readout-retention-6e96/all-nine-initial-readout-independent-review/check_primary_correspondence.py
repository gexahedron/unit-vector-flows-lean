from pathlib import Path
import json,re,difflib,hashlib
ns={};tool=Path('/tmp/jain-6e96-all-nine-initial-selection-review/check_erased_contracts.py').read_text();exec(tool[:tool.index('pd={}')],ns)
root=ns['root'];decls=ns['decls'];norm=ns['norm'];clean=ns['clean']
rename={
 'ordinaryIncoming_initial_namedChart':'exists_braneCompactContinuation_regularChart',
 'residual_OrdinaryFamilyRegular':'residual_retainedOrdinaryFamily_regular',
 'residual_CompactPhysicalFamilyRegular':'residual_retainedCompactPhysicalFamily_regular',
 'residual_CompactFinalFamilyRegular':'residual_retainedCompactFinalFamily_regular',
 'residual_IncomingToOrdinaryFamilyRegular':'residual_retainedIncomingToOrdinaryFamily_regular',
 'residual_OrdinaryToIncomingFamilyRegular':'residual_retainedOrdinaryToIncomingFamily_regular',
}
def erase(x):
 x=ns['erase'](x).replace('_withReadoutGeometry','')
 x=x.replace('residual_nativeRegularAtWithChart_of_retainedCharts','residual_nativeRegularAt_of_retainedCharts')
 # After the first name substitution NativeRegularAtWithChart has already erased.
 x=x.replace('∧\n      Nonempty (ChartReadoutGeometry incl C)','').replace('∧\n        Nonempty (ChartReadoutGeometry incl C)','')
 for a,b in rename.items():x=re.sub(r'(?<![\w.])'+re.escape(a)+r'(?![\w.])',b,x)
 if x.startswith('private theorem '):x=x[len('private '):]
 return x
pd={}
for f in (root/'production').glob('*.lean'):
 for n,(b,k) in decls(f).items():pd[n]=(b.removeprefix('private '),k,f.name)
rows=[];inventory=[]
for f in sorted((root/'candidate').glob('*.lean')):
 d=decls(f);raw=f.read_text();c=clean(raw)
 inv={'file':f.name,'public_theorems':[],'public_definitions':[],'private_helpers':[],'local_instance_commands':len(re.findall(r'^local instance\b',c,re.M)),'proof_local_let_bindings':len(re.findall(r'^\s+let (?:_|_inst\w*|inst\w*)\s*:',c,re.M))}
 for n,(b,k) in d.items():
  field='private_helpers' if b.startswith('private ') else ('public_theorems' if k=='theorem' else 'public_definitions');inv[field].append(n)
  en=n.replace('_withReadoutGeometry','').replace('WithReadout','');en=rename.get(en,en)
  if en not in pd:continue
  e=erase(b);old=pd[en][0]
  # Function-valued theorem uses := for its body; all explicit binders precede the first ':=' except no such local default binders occur here.
  eh=e.split(':=',1)[0];oh=old.split(':=',1)[0]
  row={'candidate':f.name,'name':n,'production':pd[en][2],'original_name':en,'erased_statement_equal':norm(eh)==norm(oh),'erased_whole_command_equal':norm(e)==norm(old)}
  if not row['erased_statement_equal']:row['statement_diff']=''.join(difflib.unified_diff(norm(oh).split(' '),norm(eh).split(' '),lineterm='\n'))
  rows.append(row)
 inventory.append(inv)
(root/'PRIMARY-CORRESPONDENCE.json').write_text(json.dumps({'method':'Source-only explicit property/name erasure; normalized whitespace; not elaborated equality or compiler validation.','renaming':rename,'rows':rows},ensure_ascii=False,indent=2)+'\n')
counts={k:sum((len(i[k]) if isinstance(i[k],list) else i[k]) for i in inventory) for k in inventory[0] if k!='file'}
(root/'SOURCE-WRITTEN-INVENTORY.json').write_text(json.dumps({'scope':'Source-written commands only; generated actual origins remain unknown until fresh audit.','counts':counts,'owners':inventory},ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'counts':counts,'matched':len(rows),'statements_equal':sum(r['erased_statement_equal'] for r in rows),'whole_commands_equal':sum(r['erased_whole_command_equal'] for r in rows),'mismatches':[r for r in rows if not r['erased_statement_equal']]},ensure_ascii=False,indent=2))
