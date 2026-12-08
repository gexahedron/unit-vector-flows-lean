module

public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsSource

/-! Uniform compact selected density domination and exact transport
of the unmodified embedded derivative under horizontal shifts. No
globally autonomous model strip is used. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

/-- Horizontal translation does not alter the original embedded derivative
when it is read at the corresponding translated physical point. -/
theorem embedded_continuation_shifted_gradient_eq
    {A H M V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] {I : ModelWithCorners ℝ A H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {form : SmoothTwoForm I M} {D : ContinuationData form}
    {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)}
    {e : M → V} (he : ContMDiff I 𝓘(ℝ,V) 1 e)
    (u : ContinuationStrip D lower upper input output) (a : ℝ) {q : (ℝ × ℝ)}
    (hq : q ∈ openStrip) :
    fderivWithin ℝ (e ∘ stripMap (compactStripShift a u.map)) closedStrip q =
      fderivWithin ℝ (e ∘ stripMap u.map) closedStrip (q + (a,0)) := by
  let T := fun z : (ℝ × ℝ) ↦ z + (a,0)
  let f := e ∘ stripMap u.map
  have hMap : e ∘ stripMap (compactStripShift a u.map) = f ∘ T := by
    funext z
    rcases z with ⟨s,t⟩
    simp [T,f]
  have hq' : T q ∈ openStrip := by simpa [T,openStrip] using hq
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hc : closedStrip ∈ 𝓝 q :=
    mem_of_superset (ho.mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hc' : closedStrip ∈ 𝓝 (T q) :=
    mem_of_superset (ho.mem_nhds hq') (fun _ h ↦ Ioo_subset_Icc_self h)
  have hfSm : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,V) 1 f closedStrip :=
    he.comp_contMDiffOn (u.smooth.of_le (by simp))
  have hf := (hfSm.contMDiffAt hc').contDiffAt.differentiableAt (by simp)
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (hasFDerivAt_id q).add_const (a,0)
  rw [hMap,fderivWithin_of_mem_nhds hc,fderivWithin_of_mem_nhds hc',
    fderiv_comp q hf hT.differentiableAt,hT.fderiv,ContinuousLinearMap.comp_id]

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "I" => sphereProductModel (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

/-- Uniform native density bound at every physical longitudinal
position of the exact selected member. -/
theorem compact_selected_original_density_le_gradient
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) {lower upper : ChordInterval → Set X}
    {input output : C(ChordInterval, X)} :
    ∃ C > 0, ∃ A ≥ 0,
      ∀ (u : ContinuationStrip (F.family.data b) lower upper input output) (q : R2), q ∈ openStrip →
        let g := ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip q‖
        continuationDensity (F.family.data b) u.map q ≤ C * (g * (g + A)) := by
  obtain ⟨C,hC,hform⟩ := StripCompactness.exists_abs_eval₂_le_ambient_tangent_product Ω
    (sphereProductInclusion_isometry (Dart E)).isEmbedding (sphereProductInclusion_isImmersion (Dart E))
  obtain ⟨A,hA,hBound⟩ := compact_selected_embedded_hamiltonian_uniform_bound F b
  refine ⟨C,hC,A,hA,?_⟩
  intro u q hq
  let J := fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip q
  let x := stripMap u.map q
  let XH := (Ω).hamiltonianVectorField (fun y ↦ (F.family.data b).hamiltonian (q,y)) x
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hc : closedStrip ∈ 𝓝 q :=
    mem_of_superset (ho.mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hm := ((u.smooth.mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
    (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  have hchain (a : R2) : mvfderiv I ι x (mfderiv IR I (stripMap u.map) q a) = J a := by
    change _ = fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip q a
    rw [fderivWithin_of_mem_nhds hc,← mvfderiv_eq_fderiv_apply,
      mvfderiv_comp_apply q ((sphereProductInclusion_contMDiff (Dart E)).mdifferentiable (by simp) _) hm]
  have hS : ‖J (1,0)‖ ≤ ‖J‖ := (J.le_opNorm _).trans (by simp)
  have hT : ‖J (0,1)‖ ≤ ‖J‖ := (J.le_opNorm _).trans (by simp)
  change (Ω).eval₂ x (mfderiv IR I (stripMap u.map) q (1,0))
    (mfderiv IR I (stripMap u.map) q (0,1) - XH) ≤ C * (‖J‖ * (‖J‖ + A))
  apply (le_abs_self _).trans
  refine (hform x _ _).trans ?_
  rw [map_sub,hchain (1,0),hchain (0,1)]
  have hH : ‖mvfderiv I ι x XH‖ ≤ A := hBound q (Ioo_subset_Icc_self hq) x
  have hd : ‖J (0,1) - mvfderiv I ι x XH‖ ≤ ‖J‖ + A :=
    (norm_sub_le _ _).trans (add_le_add hT hH)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hS hd (norm_nonneg _) (norm_nonneg _)) hC.le

/-- The literal compact sphere-product derivative readback. -/
theorem compact_selected_shifted_gradient_eq
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set X}
    {input output : C(ChordInterval, X)}
    (u : ContinuationStrip D lower upper input output) (a : ℝ) {q : R2}
    (hq : q ∈ openStrip) :
    fderivWithin ℝ (ι ∘ stripMap (compactStripShift a u.map)) closedStrip q =
      fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip (q + (a,0)) :=
  embedded_continuation_shifted_gradient_eq
    ((sphereProductInclusion_contMDiff (Dart E)).of_le (by simp)) u a hq

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_original_density_le_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_original_density_le_gradient

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_shifted_gradient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_shifted_gradient_eq


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.embedded_continuation_shifted_gradient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.embedded_continuation_shifted_gradient_eq
