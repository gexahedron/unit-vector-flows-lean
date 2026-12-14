module

public import JainFirst.Pairwise.PairSquareSupport
public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input
public import JainFirst.Floer.StripQuotientClass
import JainFirst.Pairwise.TrineHeightCriticalWeight
import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum
import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripQuotientClass
import Mathlib.Topology.Homeomorph.Lemmas

/-! Real charts on the actual diagonal class fibre in the native labels.
Pull back one native class to an open union of global class fibres.
No injectivity of the integral label-change homomorphism is required. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 NativeTrineIndexTwoBreaking
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Topology.ProperRay

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

/-- Restrict a neighbourhood model to an open set before using it as a
coordinate. Every point of that open set has the same local model. -/
private theorem model_stratum_locallyReal
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (hS : ∀ x, x ∈ S ↔ LocalOpenModel x ℝ) (e : S ≃ₜ Y) :
    LocallyReal Y := by
  intro y
  obtain ⟨U,hU,V,hV,⟨p⟩⟩ := (hS _).1 (e.symm y).property
  obtain ⟨W,hWU,hW,hy⟩ := mem_nhds_iff.1 hU
  have hWS : W ⊆ S := fun z hz ↦ (hS z).2
    ⟨U,mem_of_superset (hW.mem_nhds hz) hWU,V,hV,⟨p⟩⟩
  have hi : IsOpenEmbedding (Set.inclusion hWU) :=
    .inclusion _ (hW.preimage continuous_subtype_val)
  have hj : IsOpenEmbedding (Set.inclusion hWS) :=
    .inclusion _ (hW.preimage continuous_subtype_val)
  have hk := e.isOpenEmbedding.comp hj
  have hφ := hV.isOpenEmbedding_subtypeVal.comp (p.isOpenEmbedding.comp hi)
  exact ⟨_,hk.isOpen_range,⟨⟨(e.symm y).val,hy⟩,e.apply_symm_apply y⟩,_,
    hφ.comp hk.isEmbedding.toHomeomorph.symm.isOpenEmbedding⟩

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (K : RetainedInput ε hε hπ)
  (i : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators)

local notation "D" => K.family.data K.parameter
local notation "N" => Subtype (fun u : Floer.Strip D i i ↦ Floer.Strip.Nonstationary u)
local notation "Y" => Floer.StripModuli (nativeLabelChord i) (nativeLabelChord i)

/-- A genuine representative of this orbit, with the original unquotiented
spatial index in the retained system at its one selected weight. -/
def retainedPairSquareIndexTwo (q : Y) : Prop :=
  ∃ u : N, nativeLabelModuliHomeomorph (stripPoint D i i u) = q ∧
    K.localSystem.index u.val = 2

/-- The charts field of PairSquare.Ends, for every native signed class.
Its open pullback uses the representative criterion underlying
retainedTrineFullIndexTwoClassHomeomorph on the same original packet. -/
theorem retained_pairSquare_charts :
    ∀ A, LocallyReal (PairSquare.Fibre (retainedPairSquareIndexTwo K i)
      (fun q ↦ q.polygonClass) A) := by
  intro A
  let e : Floer.StripModuli i i ≃ₜ Y := nativeLabelModuliHomeomorph
  let S := {q : Floer.StripModuli i i | (e q).polygonClass = A}
  have read (u : N) : (e (stripPoint D i i u)).polygonClass =
      trineGlobalClassToNative u.val.polygonClass :=
    (trineGlobalClassToNative_strip u.val).symm
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.2
    intro q hq
    obtain ⟨u,hu⟩ := Quotient.exists_rep q
    change stripPoint D i i u = q at hu
    have ho := isOpen_retained_trine_native_class_subspace
      K.family K.parameter i i u.val.polygonClass
    refine mem_of_superset (ho.mem_nhds ?_) ?_
    · rw [← hu]
      exact (stripPoint_mem_retained_trine_native_class_subspace
        K.family K.parameter i i u.val.polygonClass u).2 rfl
    · intro r hr
      obtain ⟨v,hv⟩ := Quotient.exists_rep r
      change stripPoint D i i v = r at hv
      rw [← hv] at hr
      have hc := (stripPoint_mem_retained_trine_native_class_subspace
        K.family K.parameter i i u.val.polygonClass v).1 hr
      change (e q).polygonClass = A at hq
      change (e r).polygonClass = A
      rw [← hv, read v, hc, ← read u, hu]
      exact hq
  let f : S → Y := fun q ↦ e q.val
  have hf : IsEmbedding f := e.isEmbedding.comp hS.isOpenEmbedding_subtypeVal.isEmbedding
  let Z := {q : Y | retainedPairSquareIndexTwo K i q ∧ q.polygonClass = A}
  have hZ : Z ⊆ range f := by
    intro q hq
    have hq' : e.symm q ∈ S := by
      change (e (e.symm q)).polygonClass = A
      rw [e.apply_symm_apply]
      exact hq.2
    exact ⟨⟨e.symm q,hq'⟩,e.apply_symm_apply q⟩
  refine model_stratum_locallyReal (f ⁻¹' Z) ?_ (hf.homeomorphOfSubsetRange hZ)
  intro q
  have atRep (v : N) (hv : stripPoint D i i v = q.val) :
      LocalOpenModel q ℝ ↔ RetainedTrineActualFullIndexTwo K.family K.parameter v.val K.weight := by
    have hm : stripPoint D i i v ∈ S := hv.symm ▸ q.property
    have he := retained_trine_representative_localInterval_iff_index_two
      K.family K.parameter K.packet v hS hm
    have hq : (⟨stripPoint D i i v,hm⟩ : S) = q := Subtype.ext hv
    rwa [hq] at he
  change (retainedPairSquareIndexTwo K i (e q.val) ∧ (e q.val).polygonClass = A) ↔ _
  constructor
  · rintro ⟨⟨v,hv,hi⟩,_⟩
    refine (atRep v (e.injective hv)).2
      ⟨K.localSystem.transport v.val,K.localSystem.certified v.val,?_⟩
    exact hi ▸ K.localSystem.hasIndex v.val
  · intro h
    obtain ⟨v,hv⟩ := Quotient.exists_rep q.val
    obtain ⟨T,hCert,hIndex⟩ := (atRep v hv).1 h
    exact ⟨⟨v,congrArg e hv,local_index_eq_of_certified K v.val T 2 hCert hIndex⟩,q.property⟩

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_charts
