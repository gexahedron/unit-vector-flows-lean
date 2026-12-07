module

public import JainFirst.ParametricTransversality
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Local regular parameters on the original native solution topology

The first theorem applies Sard--Smale to one original smooth joint section.
The second transports its exceptional set through a supplied native zero
homeomorphism. The homeomorphism must read back the very same parameter
and physical map. No choice of another section, solution, parameter or
derivative is made by this transport.

These are local supporting theorems. Their native geometric hypotheses
are discharged by the compact and moving continuation chart attachments.
-/

public noncomputable section

open Filter Function Set TauCeti TopologicalSpace Topology
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false

section LocalSection

variable {X P Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A single closed nowhere-dense parameter set contains every failure of
state surjectivity near the given zero of the same original joint section.
The state index is arbitrary; the section is smooth to all orders. -/
theorem exists_localRegularParameters
    {f : X × P → Y} {z₀ : X × P} {W : Set (X × P)}
    (hW : IsOpen W) (hzW : z₀ ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hz : f z₀ = 0)
    (hFred : ((fderiv ℝ f z₀).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (hOnto : Surjective (fderiv ℝ f z₀)) :
    ∃ V : Set (X × P), IsOpen V ∧ z₀ ∈ V ∧ V ⊆ W ∧
      ∃ Bad : Set P, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ q ∈ V, f q = 0 → q.2 ∉ Bad →
          Surjective (fderiv ℝ (fun x ↦ f (x,q.2)) q.1) := by
  let z : {q : X × P | f q = 0} := ⟨z₀,hz⟩
  obtain ⟨Q,hQ,Bad,hBad,hTest⟩ :=
    exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl z
      (hf.contDiffAt (hW.mem_nhds hzW)) hFred hOnto (by simp)
  obtain ⟨Q₀,hQ₀,hQ₀Q⟩ := (mem_nhds_subtype _ z Q).1 hQ
  obtain ⟨V,hV,hVo,hzV⟩ := mem_nhds_iff.1 (inter_mem hQ₀ (hW.mem_nhds hzW))
  refine ⟨V,hVo,hzV,fun q hq ↦ (hV hq).2,closure Bad,isClosed_closure,
    hBad.closure,?_⟩
  intro q hq hZero hAvoid
  have hDiff : DifferentiableAt ℝ f q :=
    (hf.contDiffAt (hW.mem_nhds (hV hq).2)).differentiableAt (by simp)
  rw [JainFirst.fderiv_fixedParameter hDiff]
  by_contra hNot
  exact hAvoid (subset_closure (hTest ⟨q,hZero⟩ (hQ₀Q (hV hq).1) hNot))

end LocalSection

section NativeTransport

variable {X P Y T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [TopologicalSpace T]

/-- Pull the local regular-parameter conclusion to the entire original
native carrier near this solution. `Regular` must be justified by the
state derivative of the same section at the represented state. The
literal parameter and map readback is used both at the centre and at
every nearby native solution. -/
theorem exists_nativeLocalRegularParameters
    {f : X × P → Y} {x₀ : X} {p₀ : P} (readout : X → T)
    (Native Regular : P × T → Prop)
    (hNative₀ : Native (p₀,readout x₀))
    {W N : Set (X × P)} {O : Set (P × T)}
    (hW : IsOpen W) (hzW : (x₀,p₀) ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hz : f (x₀,p₀) = 0)
    (hFred : ((fderiv ℝ f (x₀,p₀)).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (hOnto : Surjective (fderiv ℝ f (x₀,p₀)))
    (hzN : (x₀,p₀) ∈ N) (hO : IsOpen O)
    (e : {q : X × P // q ∈ N ∧ f q = 0} ≃ₜ
      {q : P × T // q ∈ O ∧ Native q})
    (hRead : ∀ q, (e q).val = (q.val.2,readout q.val.1))
    (hRegular : ∀ q ∈ W, f q = 0 →
      Surjective (fderiv ℝ (fun x ↦ f (x,q.2)) q.1) →
      Regular (q.2,readout q.1)) :
    ∃ U : Set {q : P × T // Native q}, IsOpen U ∧
      (⟨(p₀,readout x₀),hNative₀⟩ : {q : P × T // Native q}) ∈ U ∧
      ∃ Bad : Set P, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ q ∈ U, q.val.1 ∉ Bad → Regular q.val := by
  obtain ⟨V,hV,hzV,hVW,Bad,hBc,hBn,hReg⟩ :=
    exists_localRegularParameters hW hzW hf hz hFred hOnto
  let Z := {q : X × P // q ∈ N ∧ f q = 0}
  let C := {q : P × T // Native q}
  let C₀ := {q : P × T // q ∈ O ∧ Native q}
  let O' : Set C := {q | q.val ∈ O}
  have hO' : IsOpen O' := hO.preimage continuous_subtype_val
  let reindex : C₀ ≃ₜ O' :=
    { toFun := fun q ↦ ⟨⟨q.val,q.property.2⟩,q.property.1⟩
      invFun := fun q ↦ ⟨q.val.val,q.property,q.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by
        change Continuous (fun q : {q : P × T // q ∈ O ∧ Native q} ↦
          (⟨⟨q.val,q.property.2⟩,q.property.1⟩ : O'))
        exact (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := by
        change Continuous (fun q : {q : {q : P × T // Native q} // q.val ∈ O} ↦
          (⟨q.val.val,q.property,q.val.property⟩ : C₀))
        exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let g : Z → C := fun q ↦ (reindex (e q)).val
  have hg : IsOpenEmbedding g :=
    hO'.isOpenEmbedding_subtypeVal.comp (reindex.isOpenEmbedding.comp e.isOpenEmbedding)
  let V' : Set Z := {q | q.val ∈ V}
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  let z : Z := ⟨(x₀,p₀),hzN,hz⟩
  have hgRead (q : Z) : (g q).val = (q.val.2,readout q.val.1) := hRead q
  have hg₀ : g z = (⟨(p₀,readout x₀),hNative₀⟩ : C) :=
    Subtype.ext (hgRead z)
  refine ⟨g '' V',hg.isOpenMap _ hV',⟨z,hzV,hg₀⟩,Bad,hBc,hBn,?_⟩
  rintro q ⟨y,hy,rfl⟩ hAvoid
  rw [hgRead] at hAvoid ⊢
  exact hRegular y.val (hVW hy) y.property.2
    (hReg y.val hy y.property.2 hAvoid)

end NativeTransport

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
