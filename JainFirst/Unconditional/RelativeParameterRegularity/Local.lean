module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityLocal
public import TauCeti.Analysis.Fredholm.SmallPerturbation
public import JainFirst.Pairwise.CobordismFixedBoundaryCountableRegularityCover
public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions

/-!
# Local regular parameters in the native topology

The real neck belongs to the domain of the fixed-parameter operator.
Regroup the factors before applying the Banach parameter theorem. Transfer
the open neighbourhood back through the given homeomorphism of zero sets.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart

open JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {X P Y M Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
  {time : Z → ℝ} {param : Z → P} {readout : Z → M}
  {F : X × (ℝ × P) → Y} {R : X × (ℝ × P) → M} {N : Set (X × (ℝ × P))}
  (C : OriginalZeroChart time param readout F R N)

/-- The regular zero represents the original native point, with its own
parameter, geometric neck and physical map. The derivative includes the
neck direction and holds the relative parameter fixed. -/
def RegularAt (k : ℤ) (z : Z) : Prop :=
  ∃ q : {q : X × (ℝ × P) // q ∈ N ∧ F q = 0},
    (C.zeroHomeomorph q).val = z ∧ time z = q.val.2.1 ∧ param z = q.val.2.2 ∧
    readout z = R q.val ∧
    let D := fderiv ℝ (fun x : X × ℝ ↦ F (x.1,(x.2,param z))) (q.val.1,time z)
    D.IsFredholm ∧ D.index = k ∧ Surjective D

variable [CompleteSpace X] [CompleteSpace P] [CompleteSpace Y]

/-- Every bad parameter near this native solution lies in one closed
nowhere dense set in the original parameter Hilbert space. -/
theorem local_regular_parameters
    (q₀ : {q : X × (ℝ × P) // q ∈ N ∧ F q = 0})
    (hSmooth : ContDiffOn ℝ ∞ F N)
    (hFred : (fderiv ℝ (fun x : X × ℝ ↦ F (x.1,(x.2,q₀.val.2.2)))
      (q₀.val.1,q₀.val.2.1)).IsFredholm)
    (hOnto : Surjective (fderiv ℝ F q₀.val)) :
    ∃ U ∈ 𝓝 (C.zeroHomeomorph q₀).val, ∃ B : Set P,
      IsClosed B ∧ IsNowhereDense B ∧ ∀ z ∈ U, param z ∉ B →
        C.RegularAt (fderiv ℝ (fun x : X × ℝ ↦ F (x.1,(x.2,q₀.val.2.2)))
          (q₀.val.1,q₀.val.2.1)).index z := by
  let e := ContinuousLinearEquiv.prodAssoc ℝ X ℝ P
  let a := e.symm q₀.val
  let f := F ∘ e
  have ha : a ∈ e ⁻¹' N := q₀.property.1
  have hW : IsOpen (e ⁻¹' N) := C.sourceDomain_open.preimage e.continuous
  have hf : ContDiffOn ℝ ∞ f (e ⁻¹' N) :=
    hSmooth.comp e.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hda := (hf.contDiffAt (hW.mem_nhds ha)).differentiableAt (by simp)
  have hFa := (hSmooth.contDiffAt (C.sourceDomain_open.mem_nhds q₀.property.1)).differentiableAt
    (by simp)
  have hFull : Surjective (fderiv ℝ f a) := by
    have hcomp : HasFDerivAt f ((fderiv ℝ F q₀.val).comp e.toContinuousLinearMap) a :=
      hFa.hasFDerivAt.comp a e.hasFDerivAt
    rw [hcomp.fderiv]
    exact hOnto.comp e.surjective
  have hSlice : ((fderiv ℝ f a).comp (ContinuousLinearMap.inl ℝ (X × ℝ) P)).IsFredholm := by
    rw [← JainFirst.fderiv_fixedParameter (x := a.1) (p := a.2) hda]
    exact hFred
  let A (b : (X × ℝ) × P) :=
    (fderiv ℝ f b).comp (ContinuousLinearMap.inl ℝ (X × ℝ) P)
  have hc : ContinuousAt A a :=
    ((hf.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt
      (hW.mem_nhds ha)).clm_comp continuousAt_const
  obtain ⟨H,hH,hoH,haH⟩ :=
    eventually_nhds_iff.1 (hc.eventually hSlice.eventually_isFredholm_and_index_eq)
  obtain ⟨V,hV,haV,hSub,B,hB,hThin,hTest⟩ :=
    exists_localRegularParameters (hW.inter hoH) ⟨ha,haH⟩
      (hf.mono inter_subset_left) q₀.property.2 hSlice hFull
  let S := {q : X × (ℝ × P) // q ∈ N ∧ F q = 0}
  let G : S → Z := fun q ↦ (C.zeroHomeomorph q).val
  have ho : IsOpenMap G :=
    C.nativeDomain_open.isOpenMap_subtype_val.comp C.zeroHomeomorph.isOpenMap
  let V₀ : Set S := (fun q : S ↦ e.symm q.val) ⁻¹' V
  have hV₀ : IsOpen V₀ := hV.preimage (e.symm.continuous.comp continuous_subtype_val)
  refine ⟨G '' V₀,(ho _ hV₀).mem_nhds ⟨q₀,haV,rfl⟩,B,hB,hThin,?_⟩
  rintro _ ⟨q,hq,rfl⟩ hAvoid
  have ht : time (G q) = q.val.2.1 := C.time_readout q
  have hp : param (G q) = q.val.2.2 := C.parameter_readout q
  refine ⟨q,rfl,ht,hp,C.map_readout q,?_⟩
  rw [hp,ht]
  rw [hp] at hAvoid
  have hb : e.symm q.val ∈ V := hq
  have he (z : (X × ℝ) × P) (hz : z ∈ e ⁻¹' N) :
      fderiv ℝ (fun x : X × ℝ ↦ F (x.1,(x.2,z.2))) z.1 = A z :=
    JainFirst.fderiv_fixedParameter ((hf.contDiffAt
      (hW.mem_nhds hz)).differentiableAt (by simp))
  obtain ⟨hF,hI⟩ := hH _ (hSub hb).2
  rw [← he (e.symm q.val) (hSub hb).1] at hF hI
  have hi := congrArg ContinuousLinearMap.index (he a ha).symm
  exact ⟨hF,hI.trans hi,hTest (e.symm q.val) hq q.property.2 hAvoid⟩

end JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
