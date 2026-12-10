#!/usr/bin/env python3
import hashlib,json,pathlib,subprocess
BASE='61607d9d81dc6be81a988d753e797a2e6d5eaa59'
OUT=pathlib.Path(__file__).resolve().parent
ROOT=pathlib.Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
WORK=OUT.parents[4]
sha=lambda b:hashlib.sha256(b).hexdigest()
def raw(repo,c,p):return subprocess.check_output(['git','-C',str(repo),'show',c+':'+p])
blue=raw(ROOT,BASE,'blueprint/milestones.json');nodes=json.loads(blue)['nodes']
node=next(n for n in nodes if n['id']=='generic-topology--escape-from-unique-limits')
assert node['status']=='open' and node['needs']==[]
manifest=raw(ROOT,BASE,'lake-manifest.json');toolchain=raw(ROOT,BASE,'lean-toolchain')
lock=next(n for n in json.loads(manifest)['packages'] if n['name']=='mathlib')
assert lock['rev']=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
pkg=ROOT/'.lake/packages/mathlib'
assert subprocess.check_output(['git','-C',str(pkg),'rev-parse','HEAD'],text=True).strip()==lock['rev']
paths=['Mathlib/Topology/Sequences.lean','Mathlib/Topology/Defs/Sequences.lean','Mathlib/Order/Filter/AtTopBot/Basic.lean','Mathlib/Order/Filter/AtTopBot/Tendsto.lean','Mathlib/Algebra/Order/Archimedean/Defs.lean','Mathlib/Algebra/Order/Archimedean/Real/Basic.lean']
bindings={}
for p in paths:
 b=raw(pkg,lock['rev'],p);assert (pkg/p).read_bytes()==b
 bindings[p]={'sha256':sha(b),'git_blob_sha1':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest(),'current_bytes_equal_pinned':True}
seq=(pkg/paths[0]).read_text()
assert 'theorem IsCompact.tendsto_subseq {s : Set X} {x : ℕ → X} (hs : IsCompact s) (hx : ∀ n, x n ∈ s)' in seq
assert '∃ a ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)' in seq
api_lines={paths[0]:{'IsCompact.tendsto_subseq':298,'FirstCountableTopology_context':284},paths[2]:{'Filter.eventually_atTop':80,'Filter.frequently_atTop':83},paths[3]:{'Filter.tendsto_atTop':62},paths[4]:{'exists_nat_ge':67}}
draftp='docs/research/proper-ray-native-simplification-20261210/agents/escape-lean-draft/EscapeCompactDraft.lean'
draft=(WORK/draftp).read_bytes();assert sha(draft)=='1e8e7c6a543b8d231bc7878f58f8e741761e78298be9a0102ba024abb0b4388a'
out={'verdict':'ESTABLISHED_T2_EXACT_ORIGINAL_CONTRACT; canonical compilation and actual-public-type audit pending','baseline':BASE,'baseline_milestones_sha256':sha(blue),'original_node':node,'original_draft':{'path':draftp,'sha256':sha(draft),'status':'retained local uncompiled source-only draft; not present as this path in merged baseline Git tree; hash checked unchanged','difference':'Draft hNo excludes full divergent sequences; canonical proposed primary uses exact original explicit strict-subsequence exclusion. Direct compact-subsequence application, no adapter required.'},'toolchain':toolchain.decode().strip(),'toolchain_sha256':sha(toolchain),'lake_manifest_sha256':sha(manifest),'mathlib_lock':lock,'pinned_mathlib_source_bindings':bindings,'pinned_api_lines':api_lines,'expected_public_head_count':2,'required_typeclass_hypotheses':['TopologicalSpace X','FirstCountableTopology X'],'additional_native_or_topological_hypotheses':[],'primary_schema':{'c':'Set.Ici (0:ℝ) → X','hNo':'∀ s : ℕ → Set.Ici (0:ℝ), Tendsto (fun n => (s n : ℝ)) atTop atTop → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : X, ¬ Tendsto ((c ∘ s) ∘ φ) atTop (𝓝 x)','K':'Set X','hK':'IsCompact K','conclusion':'∀ᶠ t : Set.Ici (0:ℝ) in atTop, c t ∉ K'},'bound_corollary_schema':'same c,hNo,K,hK; ∃ T : Set.Ici (0:ℝ), ∀ t : Set.Ici (0:ℝ), T ≤ t → c t ∉ K','proof_steps':['Negated eventual avoidance gives frequent membership via Filter.Frequently.','Filter.frequently_atTop at nonnegative natural n yields s(n)≥n with c(s(n))∈K.','exists_nat_ge and Filter.tendsto_atTop show the actual real values s(n) tend to infinity.','IsCompact.tendsto_subseq applied to the very sequence c∘s returns x∈K, strict φ and convergence.','Apply hNo s hsTop φ hφ x directly to that convergence.','Apply Filter.eventually_atTop to obtain the actual nonnegative bound; no new hypothesis.'],'domain_shift':{'old_domain':'Set.Ioi N for any real N','shift':'R(t)=N+1+(t:ℝ), t∈Set.Ici 0','map':'c(t)=g(R(t)) exactly','cofinality':'R(t)→∞ iff t→∞, with every old R≥N+1 represented by t=R-(N+1)','bound_readback':'T yields original R0=N+1+T; all old R≥R0 satisfy the same compact avoidance','new_geometric_adapter':False,'native_No_exclusion_duty':'Still must be established for exact raw recovery, same original interior topology and same divergent subsequence; no native convergence or uniqueness is provided by this generic theorem.'},'edge_cases':['K empty: conclusion holds, no nonempty-K assumption.','X empty: c from the inhabited half-ray cannot exist, no Nonempty X assumption is needed.','Compact nonclosed K in a non-Hausdorff first-countable X is allowed: the pinned compact subsequence API returns a limit in K without T2.','Times s(n) need not be monotone or distinct; only their actual real values must diverge.','No fixed uniform x, φ, time bound over all K, or boundary exclusion radius is required.','Nonconvergent full images alone are insufficient for a single fixed sequence, but hNo universally quantifies divergent sequences and canonical signature explicitly quantifies all strict subsequences.'],'no_Lean_build_network_or_Git_mutation':True,'canonical_source_or_status_changes':False}
(OUT/'inventory.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:out[k] for k in ['verdict','baseline','toolchain','required_typeclass_hypotheses','additional_native_or_topological_hypotheses','expected_public_head_count']},indent=2))
