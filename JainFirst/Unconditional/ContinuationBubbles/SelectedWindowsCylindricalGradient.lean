module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsBlowup
public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsGradient
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-! A fixed retained cylindrical continuation has globally bounded
embedded forcing on the same compact confining region. On either tail
the Hamiltonian is the actual zero-H endpoint Hamiltonian; in the middle
the bound is on the original compact slab. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 650000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

section Generic
variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- An exact clamp equality for the target Hamiltonian functions supplies
a uniform original density comparison, on every physical window of
the strip. The clamped source map is never differentiated. -/
theorem exists_confined_original_density_le_gradient_of_clamp
    (hf : form.IsNondegenerate) {e : M → V}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ,V) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (hClamp : ∀ q : R2, (fun x ↦ D.hamiltonian (q,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 q.1),q.2),x)) :
    ∃ C > 0, ∃ A ≥ 0, ∀ (u : ContinuationStrip D lower upper input output) (q : R2),
      q ∈ openStrip → stripMap u.map q ∈ K →
      let g := ‖fderivWithin ℝ (e ∘ stripMap u.map) closedStrip q‖
      continuationDensity D u.map q ≤ C * (g * (g + A)) := by
  obtain ⟨C,hC,hform⟩ := CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined
    form he he' hK
  let X (z : R2) (x : M) := form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z,y)) x
  have hHam : ContMDiff ((IR).prod I) 𝓘(ℝ) ((0 : WithTop ℕ∞) + 1)
      (uncurry (fun z x ↦ D.hamiltonian (z,x))) := D.hamiltonian.contMDiff.of_le (by simp)
  have hX : Continuous (fun p : R2 × M ↦ (⟨p.2,X p.1 p.2⟩ : TangentBundle I M)) :=
    (hf.contMDiff_hamiltonianVectorField_uncurry (J := IR) (n := 0) (by simp) hHam).continuous
  have hE := (he'.contMDiff.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hX
  have hslab : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A,hA⟩ := (hslab.prod hK).exists_bound_of_continuousOn hE.continuousOn
  refine ⟨C,hC,max A 0,le_max_right _ _,?_⟩
  intro u q hq hqK
  let J := fderivWithin ℝ (e ∘ stripMap u.map) closedStrip q
  let x := stripMap u.map q
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hc : closedStrip ∈ 𝓝 q :=
    mem_of_superset (ho.mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hm := ((u.smooth.mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
    (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  have hchain (w : R2) : mvfderiv I e x (mfderiv IR I (stripMap u.map) q w) = J w := by
    change _ = fderivWithin ℝ (e ∘ stripMap u.map) closedStrip q w
    rw [fderivWithin_of_mem_nhds hc,← mvfderiv_eq_fderiv_apply,
      mvfderiv_comp_apply q (he'.contMDiff.mdifferentiable (by simp) _) hm]
  have hS : ‖J (1,0)‖ ≤ ‖J‖ := (J.le_opNorm _).trans (by simp)
  have hT : ‖J (0,1)‖ ≤ ‖J‖ := (J.le_opNorm _).trans (by simp)
  change form.eval₂ x (mfderiv IR I (stripMap u.map) q (1,0))
    (mfderiv IR I (stripMap u.map) q (0,1) - X q x) ≤ C * (‖J‖ * (‖J‖ + max A 0))
  apply (le_abs_self _).trans
  refine (hform x hqK _ _).trans ?_
  rw [map_sub,hchain (1,0),hchain (0,1)]
  have hXeq : X q x = X (min 1 (max 0 q.1),q.2) x := by
    dsimp [X]
    rw [hClamp q]
  have hH : ‖mvfderiv I e x (X q x)‖ ≤ max A 0 := by
    rw [hXeq]
    refine (hA ((min 1 (max 0 q.1),q.2),x) ?_).trans (le_max_left _ _)
    exact ⟨⟨⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩,Ioo_subset_Icc_self hq⟩,hqK⟩
  have hd : ‖J (0,1) - mvfderiv I e x (X q x)‖ ≤ ‖J‖ + max A 0 :=
    (norm_sub_le _ _).trans (add_le_add hT hH)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hS hd (norm_nonneg _) (norm_nonneg _)) hC.le

end Generic
section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "e" => cobordismFixedBoundary_fullAmbientInclusion RD

/-- The original selected cylindrical Hamiltonian agrees with its clamp
because both actual autonomous end Hamiltonians vanish. -/
theorem retained_cylindrical_selected_hamiltonian_eq_at_clamp
    (K : CylFamily) (c : HilbertParameters) (q : R2) :
    (fun x : Target ↦ (K.family.data c).hamiltonian (q,x)) =
      fun x ↦ (K.family.data c).hamiltonian ((min 1 (max 0 q.1),q.2),x) := by
  funext x
  by_cases hn : q.1 ≤ 0
  · rw [max_eq_left hn,min_eq_right zero_le_one]
    exact ((K.family.exact_negative c).hamiltonian q.1 hn q.2 x).trans
      ((K.family.exact_negative c).hamiltonian 0 le_rfl q.2 x).symm
  by_cases hp : 1 ≤ q.1
  · rw [max_eq_right (zero_le_one.trans hp),min_eq_left hp]
    exact ((K.family.exact_positive c).hamiltonian q.1 hp q.2 x).trans
      ((K.family.exact_positive c).hamiltonian 1 le_rfl q.2 x).symm
  rw [max_eq_right (le_of_not_ge hn),min_eq_right (le_of_not_ge hp)]

/-- Every genuine selected cylindrical concentration point (including
either autonomous side on its prescribed shift) yields unbounded
embedded derivatives of the original strips along a further subsequence. -/
theorem retained_cylindrical_bubble_window_blowup
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {shift : ℕ → ℝ} {δ : ℝ} {Z : Finset R2} {v : R2 → Target}
    (h : NativeSelectedBubbleWindows u σ shift δ Bret Z v) {q : R2} (hq : q ∈ Z) :
    ∃ (τ : ℕ → ℕ) (x : ℕ → R2), StrictMono τ ∧ (∀ n, x n ∈ openStrip) ∧
      Tendsto x atTop (𝓝 q) ∧
      Tendsto (fun n ↦ selectedBubbleWindowGradient (e : Target → _) u
        (σ ∘ τ) (shift ∘ τ) n (x n)) atTop atTop := by
  have heIso := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  obtain ⟨C,hC,A,hA,hBound⟩ := exists_confined_original_density_le_gradient_of_clamp
    (D := K.family.data c) (lower := Lret) (upper := fun _ ↦ Uret)
    (input := i.val) (output := o.val)
    hf heIso.isEmbedding (e).isImmersion h.compact
    (retained_cylindrical_selected_hamiltonian_eq_at_clamp hQ W s p b K c)
  refine h.exists_embedded_gradient_blowup hq hC hA (Eventually.of_forall fun n x hx ↦ ?_)
  have hx' : x + (shift n,0) ∈ openStrip := by simpa [openStrip,Prod.add_def] using hx.2
  have hm := h.confined n (Ioo_subset_Icc_self hx.2)
  rw [selectedBubbleWindowMap_eq] at hm
  simpa only [selectedBubbleWindowGradient,selectedBubbleWindowMap,
    embedded_continuation_shifted_gradient_eq ((e).contMDiff.of_le (by simp))
      (u (σ n)) (shift n) hx.2] using hBound (u (σ n)) _ hx' hm

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_confined_original_density_le_gradient_of_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_confined_original_density_le_gradient_of_clamp

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_selected_hamiltonian_eq_at_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_selected_hamiltonian_eq_at_clamp

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_bubble_window_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_bubble_window_blowup

