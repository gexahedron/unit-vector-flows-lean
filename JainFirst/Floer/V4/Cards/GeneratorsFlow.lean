module

public import JainFirst.Floer.Strip
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual chords and the time-one endpoint equation

On a compact manifold the smooth time-dependent Hamiltonian field has a complete
suspension. Its time-one endpoint equation parametrizes the actual `HamiltonianChord`
type. In particular, initial evaluation is injective; ODE uniqueness is proved using
the existing time-dependent flow, rather than requested as an extra hypothesis.

The chord equation is imposed only on the open interval in the frozen definition.
We first compare at an interior time and then extend by continuity to both endpoints.
No nondegeneracy or finiteness assertion is built into the flow or endpoint set.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (D : StripData form) (hform : form.IsNondegenerate)

/-- The actual time-dependent Hamiltonian vector field of the strip datum. -/
def chordVectorField (t : ℝ) (p : M) : TangentSpace I p :=
  form.hamiltonianVectorField (fun q ↦ D.hamiltonian (t, q)) p

include hform

omit [BoundarylessManifold I M] [CompactSpace M] in
private theorem chordVectorField_smooth :
    ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, chordVectorField D p.1 p.2⟩ : TangentBundle I M)) := by
  unfold chordVectorField
  have hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (∞ + 1)
      (uncurry (fun t x ↦ D.hamiltonian (t, x))) := by
    have he : uncurry (fun t x ↦ D.hamiltonian (t, x)) = D.hamiltonian := rfl
    rw [he]
    exact D.hamiltonian.contMDiff
  have hs := hform.contMDiff_hamiltonianVectorField_uncurry (J := 𝓘(ℝ))
    (n := ∞) (by simp) hH
  exact hs

private theorem chordVectorField_complete :
    IsCompleteVectorField (timeDependentSuspensionField (chordVectorField D)) := by
  exact isCompleteVectorField_timeDependentSuspensionField
    ((chordVectorField_smooth D hform).of_le (by simp)) isCompact_univ (by simp)

/-- The Hamiltonian time map, with initial time and final time specified separately. -/
def chordFlow (s t : ℝ) (p : M) : M :=
  timeDependentFlowOf (chordVectorField D) s t p

/-- The actual Hamiltonian flow is jointly smooth in both times and the initial point. -/
theorem chordFlow_contMDiff :
    ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod I) I ∞
      (fun p : (ℝ × ℝ) × M ↦ chordFlow D p.1.1 p.1.2 p.2) :=
  contMDiff_timeDependentFlowOf (chordVectorField_complete D hform) (by simp)
    (chordVectorField_smooth D hform)

/-- Composing two time maps gives the time map between the external times. -/
theorem chordFlow_trans (r s t : ℝ) (p : M) :
    chordFlow D s t (chordFlow D r s p) = chordFlow D r t p :=
  timeDependentFlowOf_trans (chordVectorField_complete D hform)
    ((chordVectorField_smooth D hform).of_le (by simp)) r s t p

omit hform [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The time map at equal times is the identity. -/
@[simp] theorem chordFlow_self (s : ℝ) (p : M) : chordFlow D s s p = p :=
  timeDependentFlowOf_self _ _ _

private theorem chordFlow_hasMFDerivAt (s t : ℝ) (p : M) :
    HasMFDerivAt 𝓘(ℝ) I (fun u ↦ chordFlow D s u p) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chordVectorField D t (chordFlow D s t p))) := by
  exact hasMFDerivAt_timeDependentFlowOf
    ((chordVectorField_smooth D hform).of_le (by simp))
    (by rw [timeDependentFlowDomain_eq_univ (chordVectorField_complete D hform)]; trivial)

variable {L₀ L₁ : Set M}

omit hform [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
private theorem chord_hasMFDerivAt (g : HamiltonianChord D L₀ L₁)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasMFDerivAt 𝓘(ℝ) I (g.val ∘ chordParameter) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (chordVectorField D t (g.val (chordParameter t)))) := by
  have hd := (g.property.2.2.1.mdifferentiableOn (by simp)).mdifferentiableAt
    (Icc_mem_nhds ht.1 ht.2)
  have hv : Manifold.curveVelocity I (g.val ∘ chordParameter) t =
      chordVectorField D t (g.val (chordParameter t)) := by
    rw [Manifold.curveVelocity_apply]
    exact g.property.2.2.2 t ht
  have hh := Manifold.hasMFDerivAt_curveVelocity hd
  rw [hv] at hh
  exact hh

private theorem chord_eq_flow_from_interior (g : HamiltonianChord D L₀ L₁)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chordFlow D s t (g.val (chordParameter s)) = g.val (chordParameter t) := by
  have hc : Continuous (fun u ↦ chordFlow D s u (g.val (chordParameter s))) :=
    ((chordFlow_contMDiff D hform).comp
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).continuous
  have hg : Continuous (g.val ∘ chordParameter) :=
    g.val.continuous.comp continuous_projIcc
  have he : Ioo (0 : ℝ) 1 ⊆
      {u | chordFlow D s u (g.val (chordParameter s)) = g.val (chordParameter u)} := by
    intro u hu
    exact timeDependentFlowOf_eq_of_hasMFDerivAt
      ((chordVectorField_smooth D hform).of_le (by simp))
      (fun _ hv ↦ chord_hasMFDerivAt D g hv) hs hu
  have hclosed := (isClosed_eq hc hg).closure_subset_iff.mpr he
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclosed
  exact hclosed ht

/-- Every actual chord is the Hamiltonian flow of its initial endpoint, including at
both boundary times. There is no endpoint ODE hypothesis. -/
theorem chord_eq_flow (g : HamiltonianChord D L₀ L₁) (t : ChordInterval) :
    chordFlow D 0 t.val (g.val chordStart) = g.val t := by
  have h₀ := chord_eq_flow_from_interior D hform g
    (s := 1 / 2) (by norm_num) (t := 0) (by simp)
  have ht := chord_eq_flow_from_interior D hform g
    (s := 1 / 2) (by norm_num) (t := t.val) t.property
  have hp : chordParameter t.val = t := by
    exact projIcc_of_mem _ t.property
  have hz : chordParameter 0 = chordStart := by ext; simp [chordParameter, projIcc]
  rw [hz] at h₀
  rw [← h₀, chordFlow_trans D hform]
  exact ht.trans (congrArg g.val hp)

/-- Uniqueness for actual Hamiltonian chords: their initial endpoints determine them. -/
theorem chord_initial_injective :
    Injective (fun g : HamiltonianChord D L₀ L₁ ↦ g.val chordStart) := by
  intro g h he
  change g.val chordStart = h.val chordStart at he
  apply Subtype.ext
  ext t
  rw [← chord_eq_flow D hform g t, ← chord_eq_flow D hform h t, he]

/-- The time-one endpoint equation for actual strip data. -/
def chordInitialPoints (L₀ L₁ : Set M) : Set M :=
  L₀ ∩ chordFlow D 0 1 ⁻¹' L₁

/-- Initial evaluation takes an actual chord to a solution of the endpoint equation. -/
def chordInitialPoint (g : HamiltonianChord D L₀ L₁) : chordInitialPoints D L₀ L₁ :=
  ⟨g.val chordStart, g.property.1, by
    change chordFlow D 0 1 (g.val chordStart) ∈ L₁
    rw [chord_eq_flow D hform g chordFinish]
    exact g.property.2.1⟩

/-- The actual chord obtained by flowing a solution of the endpoint equation. -/
def chordOfInitialPoint (p : chordInitialPoints D L₀ L₁) :
    HamiltonianChord D L₀ L₁ := by
  have hs : ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ chordFlow D 0 t p.val) :=
    (chordFlow_contMDiff D hform).comp
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)
  let g : C(ChordInterval, M) :=
    ⟨fun t ↦ chordFlow D 0 t.val p.val, hs.continuous.comp continuous_subtype_val⟩
  have he : EqOn (g ∘ chordParameter) (fun t ↦ chordFlow D 0 t p.val) (Icc 0 1) := by
    intro t ht
    change chordFlow D 0 (chordParameter t).val p.val = _
    exact congrArg (fun u : ℝ ↦ chordFlow D 0 u p.val)
      (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))
  refine ⟨g, ?_, p.property.2, hs.contMDiffOn.congr he, ?_⟩
  · simpa [g] using p.property.1
  · intro t ht
    have he' : (g ∘ chordParameter) =ᶠ[𝓝 t] (fun u ↦ chordFlow D 0 u p.val) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Icc 0 1, Icc_mem_nhds ht.1 ht.2, he⟩
    have hv := Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (((chordFlow_hasMFDerivAt D hform 0 t p.val).congr_of_eventuallyEq_abuse
        he').hasMFDerivWithinAt) (uniqueDiffWithinAt_univ)
    rw [Manifold.curveVelocityWithin_univ] at hv
    rw [← Manifold.curveVelocity_apply]
    apply hv.trans
    change @Eq E (chordVectorField D t (chordFlow D 0 t p.val))
      (chordVectorField D t (g (chordParameter t)))
    exact congrArg (fun q ↦ (chordVectorField D t q : E))
      (he (Ioo_subset_Icc_self ht)).symm

/-- Actual Hamiltonian chords are in bijection with the time-one endpoint set. -/
def chordInitialEquiv : HamiltonianChord D L₀ L₁ ≃ chordInitialPoints D L₀ L₁ where
  toFun := chordInitialPoint D hform
  invFun := chordOfInitialPoint D hform
  left_inv g := by
    apply chord_initial_injective D hform
    simp [chordOfInitialPoint, chordInitialPoint]
  right_inv p := by
    apply Subtype.ext
    simp [chordOfInitialPoint, chordInitialPoint]

/-- Closed boundary supports give a compact endpoint set in the compact ambient manifold. -/
theorem isCompact_chordInitialPoints (h₀ : IsClosed L₀) (h₁ : IsClosed L₁) :
    IsCompact (chordInitialPoints D L₀ L₁) := by
  have hc : Continuous (chordFlow D 0 1) :=
    ((chordFlow_contMDiff D hform).comp
      ((contMDiff_const (c := (0, 1))).prodMk contMDiff_id)).continuous
  exact (h₀.inter (h₁.preimage hc)).isCompact

/-- A discrete time-one endpoint set gives finitely many actual chords. Compactness comes
from the closed supports; isolation remains the explicit transversality obligation. -/
theorem finite_chords_of_isDiscrete (h₀ : IsClosed L₀) (h₁ : IsClosed L₁)
    (hdiscrete : IsDiscrete (chordInitialPoints D L₀ L₁)) :
    Finite (HamiltonianChord D L₀ L₁) := by
  let := ((isCompact_chordInitialPoints D hform h₀ h₁).finite hdiscrete).to_subtype
  exact Finite.of_equiv (chordInitialPoints D L₀ L₁) (chordInitialEquiv D hform).symm

end JainFirst.Floer.V4
