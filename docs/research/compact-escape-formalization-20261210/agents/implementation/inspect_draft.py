#!/usr/bin/env python3
"""Textual draft inspection only. Does not invoke Lean, Git, builds or network."""
import hashlib,json,pathlib,re
HERE=pathlib.Path(__file__).resolve().parent;ROOT=HERE.parents[4]
sha=lambda b:hashlib.sha256(b).hexdigest()
IMPL=HERE/'proposed/JainFirst/Analysis/CompactEscape.lean';AUDIT=HERE/'proposed/JainFirst/Analysis/CompactEscapeAudit.lean';MANIFEST=HERE/'proposed/ci/lean/contributions/compact-escape-20261210.json'
def clean(s):
 out=[];i=0;depth=0;quote=False
 while i<len(s):
  if depth:
   if s[i:i+2]=='/-':depth+=1;i+=2
   elif s[i:i+2]=='-/':depth-=1;i+=2
   else:out.append('\n' if s[i]=='\n' else ' ');i+=1
  elif quote:
   if s[i]=='\\':out.extend('  ');i+=2
   elif s[i]=='"':quote=False;out.append(' ');i+=1
   else:out.append('\n' if s[i]=='\n' else ' ');i+=1
  elif s[i:i+2]=='/-':depth=1;i+=2
  elif s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  elif s[i]=='"':quote=True;out.append(' ');i+=1
  else:out.append(s[i]);i+=1
 return ''.join(out)
def imports(s):
 return [(m.group(1).strip(),m.group(2)) for m in re.finditer(r'(?m)^\s*((?:public\s+)?import(?:\s+all)?)\s+([A-Za-z0-9_.]+)',clean(s))]
impl=IMPL.read_text();audit=AUDIT.read_text();checks={}
def check(k,p):assert p,k;checks[k]='PASS'
heads=['eventually_not_mem_compact_of_no_divergent_subsequence','exists_ray_bound_of_no_divergent_subsequence']
check('exact_two_source_public_theorems',re.findall(r'(?m)^theorem\s+(\w+)',clean(impl))==heads and '@[expose] public noncomputable section' in impl)
check('exact_external_implementation_imports',imports(impl)==[('public import','Mathlib.Topology.Sequences'),('public import','Mathlib.Algebra.Order.Archimedean.Real.Basic')])
check('exact_audit_imports_no_other_Jain_helpers',imports(audit)==[('public import','JainFirst.Analysis.CompactEscape'),('import all','JainFirst.Analysis.CompactEscape'),('import','Lean')])
check('original_subsequence_clause_in_both_heads',impl.count('∀ φ : ℕ → ℕ, StrictMono φ →')==2 and impl.count('∀ x : X, ¬ Tendsto (c ∘ s ∘ φ) atTop (𝓝 x)')==2 and 'exact hNo s hsTop φ hφ x' in impl)
check('exact_original_half_ray_and_no_extra_topology', 'Ici (0 : ℝ)' in impl and '[FirstCountableTopology X]' in impl and '[T2Space X]' not in impl and '(hCont' not in impl and 'Continuous c' not in impl)
check('no_holes_axiom_or_unsafe_source_tokens',all(not re.search(r'\b(sorry|admit|axiom|unsafe)\b',clean(s)) for s in [impl,audit]))
check('actual_origin_not_name_prefix_enumeration','getModuleIdxFor? name' in audit and 'if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc' in audit and 'names.filter isPrivateName' in audit and 'auxiliary_not_required' in audit)
check('full_contract_and_kind_guards','Term.elabType contracts[i]!' in audit and 'Meta.isDefEq actualType expectedType' in audit and '| .thmInfo _ => pure ()' in audit and audit.count('∀ φ : ℕ → ℕ, StrictMono φ →')==2)
check('all_origin_recursive_std3_and_closed_body_checks','for name in names do' in audit and 'let axioms ← collectAxioms name' in audit and '#[`propext, `Classical.choice, `Quot.sound]' in audit and 'info.isUnsafe || info.isPartial' in audit and 'value.hasSorry' in audit)
check('no_audit_mathematical_proof_alias_declarations',not re.search(r'(?m)^(?:theorem|axiom|def|abbrev|opaque|example)\b',clean(audit)) and 'COMPACT_ESCAPE_AUDIT_LOCAL' in audit and 'audit_local_mathematical_credit' in audit)
manifest=json.loads(MANIFEST.read_bytes());check('unique_action_manifest_shape',manifest=={'action':'generic-topology--escape-from-unique-limits','roots':['JainFirst.Analysis.CompactEscape'],'audits':['JainFirst.Analysis.CompactEscapeAudit']})
old=ROOT/'docs/research/proper-ray-native-simplification-20261210/agents/escape-lean-draft/EscapeCompactDraft.lean';check('old_source_draft_byte_preserved',sha(old.read_bytes())=='1e8e7c6a543b8d231bc7878f58f8e741761e78298be9a0102ba024abb0b4388a')
b=json.loads((ROOT/'blueprint/milestones.json').read_bytes());node=next(n for n in b['nodes'] if n['id']==manifest['action']);(HERE/'original-action.json').write_text(json.dumps(node,ensure_ascii=False,indent=2)+'\n')
out={'schema':'compact-escape-source-inspection/v1','status':'TEXTUAL_CHECKS_ONLY_UNCOMPILED','checks':checks,'implementationSha256':sha(IMPL.read_bytes()),'auditSha256':sha(AUDIT.read_bytes()),'contributionManifestSha256':sha(MANIFEST.read_bytes()),'originalActionSha256':sha(json.dumps(node,ensure_ascii=False,sort_keys=True).encode()),'originalActionStatusAtInspection':node['status'],'LeanOrBuild':False,'GitOrNetwork':False,'modelsOrSubagents':False,'formalizationCredit':False}
(HERE/'inspection.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
