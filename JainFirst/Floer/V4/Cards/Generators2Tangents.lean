module

public import JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
public import TauCeti.Geometry.Manifold.Immersion.Differential
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-!
# The endpoint derivative and transported tangent spaces

At a solution of the actual time-one endpoint equation, the chart derivative in GEN
is exactly `dPhi ∘ di₀` on the first summand minus `di₁` on the second. For immersed
boundary parametrizations it is injective precisely when the transported tangent
spaces have zero intersection. If their dimensions sum to the ambient dimension,
this is equivalently complementarity, the usual transverse-intersection condition.

The Hamiltonian time map is a genuine diffeomorphism by completeness and ODE uniqueness.
Its derivative is therefore injective; this is proved here, not an extra hypothesis.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E E₀ E₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- The difference map of two injective tangent maps is injective exactly when their
images have zero intersection. This also applies in infinite-dimensional models. -/
theorem injective_tangentDifference_iff (A : E₀ →L[ℝ] E) (B : E₁ →L[ℝ] E)
    (hA : Injective A) (hB : Injective B) :
    Injective (A.comp (ContinuousLinearMap.fst ℝ E₀ E₁) -
      B.comp (ContinuousLinearMap.snd ℝ E₀ E₁)) ↔
        Disjoint (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap) := by
  let F := A.comp (ContinuousLinearMap.fst ℝ E₀ E₁) -
    B.comp (ContinuousLinearMap.snd ℝ E₀ E₁)
  constructor
  · intro h
    rw [disjoint_iff_inf_le]
    rintro z ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    change A u = z at hu
    change B v = z at hv
    have he : F (u, v) = F 0 := by simp [F, hu, hv]
    have hu0 : u = 0 := congrArg Prod.fst (h he)
    exact (Submodule.mem_bot ℝ).mpr (hu.symm.trans (by simp [hu0]))
  · intro h
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨u, v⟩ huv
    have he : A u = B v := sub_eq_zero.mp huv
    have hz : A u ∈ (⊥ : Submodule ℝ E) :=
      (disjoint_iff_inf_le.mp h) ⟨⟨u, rfl⟩, ⟨v, he.symm⟩⟩
    have ha : A u = 0 := (Submodule.mem_bot ℝ).mp hz
    exact Prod.ext (hA (by simpa using ha)) (hB (by simpa [ha] using he.symm))

variable {H M : Type} [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (P : StripData form) (hform : form.IsNondegenerate)

/-- The actual time map has a smooth inverse, the reverse-time map. -/
def chordTimeDiffeomorph (s t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  timeDependentFlowDiffeomorph (chordVectorField_complete P hform) (by simp)
    (chordVectorField_smooth P hform) s t

/-- The diffeomorphism constructed from the ODE is exactly GEN's Hamiltonian time map. -/
theorem chordTimeDiffeomorph_apply (s t : ℝ) (x : M) :
    chordTimeDiffeomorph P hform s t x = chordFlow P s t x := by
  exact timeDependentFlowDiffeomorph_apply _ _ _ s t x

include hform

/-- Every actual Hamiltonian time map has injective differential. -/
theorem injective_mfderiv_chordFlow (s t : ℝ) (x : M) :
    Injective (mfderiv I I (chordFlow P s t) x) := by
  have he : (chordTimeDiffeomorph P hform s t : M → M) = chordFlow P s t :=
    funext (chordTimeDiffeomorph_apply P hform s t)
  rw [← he]
  exact (chordTimeDiffeomorph P hform s t).isImmersion.mfderiv_injective (by simp) x

variable {H₀ H₁ A B : Type} [TopologicalSpace H₀] [TopologicalSpace H₁]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace H₀ A] [ChartedSpace H₁ B]
  (i₀ : A → M) (i₁ : B → M)

/-- The first boundary tangent map transported by the actual time-one flow. -/
def chordTransportedTangentMap (a : A) : E₀ →L[ℝ] E :=
  (mfderiv I I (chordFlow P 0 1) (i₀ a)).comp (mfderiv I₀ I i₀ a)

/-- The terminal boundary tangent map, read in the ambient model vector space. -/
def chordTerminalTangentMap (b : B) : E₁ →L[ℝ] E := mfderiv I₁ I i₁ b

/-- Exact comparison with GEN's derivative in its common target chart. -/
theorem mfderiv_chordEndpointDifference
    (h₀ : MDifferentiable I₀ I i₀) (h₁ : MDifferentiable I₁ I i₁)
    (p : A × B) (hp : p ∈ chordEndpointPairs P i₀ i₁) :
    mfderiv (I₀.prod I₁) 𝓘(ℝ, E) (chordEndpointDifference P i₀ i₁ p) p =
      (chordTransportedTangentMap (I₀ := I₀) P i₀ p.1).comp
          (ContinuousLinearMap.fst ℝ E₀ E₁) -
        (chordTerminalTangentMap (I := I) (I₁ := I₁) i₁ p.2).comp
          (ContinuousLinearMap.snd ℝ E₀ E₁) := by
  have hc : ContMDiff I I ∞ (chordFlow P 0 1) :=
    (chordFlow_contMDiff P hform).comp
      ((contMDiff_const (c := (0, 1))).prodMk contMDiff_id)
  have hchart :=
    (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (i₁ p.2))).hasMFDerivAt
  have hchart₀ : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I (i₁ p.2))
      (chordFlow P 0 1 (i₀ p.1))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I (i₁ p.2)) (i₁ p.2)) := by
    rw [show chordFlow P 0 1 (i₀ p.1) = i₁ p.2 from hp]
    exact hchart
  have ha := (hchart₀.comp p.1
    ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1 (h₀ p.1).hasMFDerivAt)).comp p
      (hasMFDerivAt_fst (I := I₀) (I' := I₁) p)
  have hb := (hchart.comp p.2 (h₁ p.2).hasMFDerivAt).comp p
    (hasMFDerivAt_snd (I := I₀) (I' := I₁) p)
  apply ContinuousLinearMap.ext
  intro v
  have hd := DFunLike.congr_fun (ha.sub hb).mfderiv v
  change mfderiv (I₀.prod I₁) 𝓘(ℝ, E) (chordEndpointDifference P i₀ i₁ p) p v =
    @Sub.sub E _ (mfderiv I I (chordFlow P 0 1) (i₀ p.1) (mfderiv I₀ I i₀ p.1 v.1))
      (mfderiv I₁ I i₁ p.2 v.2)
  change mfderiv (I₀.prod I₁) 𝓘(ℝ, E) (chordEndpointDifference P i₀ i₁ p) p v =
    @Sub.sub E _
      (mfderiv I 𝓘(ℝ, E) (extChartAt I (i₁ p.2)) (i₁ p.2)
        (mfderiv I I (chordFlow P 0 1) (i₀ p.1) (mfderiv I₀ I i₀ p.1 v.1)))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I (i₁ p.2)) (i₁ p.2)
        (mfderiv I₁ I i₁ p.2 v.2)) at hd
  have hchart' (w : E) : mfderiv I 𝓘(ℝ, E) (extChartAt I (i₁ p.2)) (i₁ p.2) w = w := by
    rw [mfderiv_extChartAt_self]
    rfl
  simpa only [hchart'] using hd

/-- For immersed boundary maps, GEN's nondegeneracy is the transported tangent-plane
zero-intersection condition, at every actual endpoint solution. -/
theorem nondegenerateChordEndpoints_iff_disjoint
    (h₀ : MDifferentiable I₀ I i₀) (h₁ : MDifferentiable I₁ I i₁)
    (hinj₀ : ∀ a, Injective (mfderiv I₀ I i₀ a))
    (hinj₁ : ∀ b, Injective (mfderiv I₁ I i₁ b)) :
    NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) P i₀ i₁ ↔
      ∀ p ∈ chordEndpointPairs P i₀ i₁,
        Disjoint (LinearMap.range
          (chordTransportedTangentMap (I₀ := I₀) P i₀ p.1).toLinearMap)
          (LinearMap.range (chordTerminalTangentMap (I := I) (I₁ := I₁) i₁ p.2).toLinearMap) := by
  unfold NondegenerateChordEndpoints
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [mfderiv_chordEndpointDifference P hform i₀ i₁ h₀ h₁ p hp]
  exact injective_tangentDifference_iff (E := E) (E₀ := E₀) (E₁ := E₁) _ _
    ((injective_mfderiv_chordFlow P hform 0 1 _).comp (hinj₀ p.1)) (hinj₁ p.2)

/-- In the complementary dimensions of Lagrangian boundary conditions, the condition
is precisely that the two actual transported tangent spaces are complementary. -/
theorem nondegenerateChordEndpoints_iff_isCompl
    [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]
    (h₀ : MDifferentiable I₀ I i₀) (h₁ : MDifferentiable I₁ I i₁)
    (hinj₀ : ∀ a, Injective (mfderiv I₀ I i₀ a))
    (hinj₁ : ∀ b, Injective (mfderiv I₁ I i₁ b))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E₀ + Module.finrank ℝ E₁) :
    NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) P i₀ i₁ ↔
      ∀ p ∈ chordEndpointPairs P i₀ i₁,
        IsCompl (LinearMap.range
          (chordTransportedTangentMap (I₀ := I₀) P i₀ p.1).toLinearMap)
          (LinearMap.range (chordTerminalTangentMap (I := I) (I₁ := I₁) i₁ p.2).toLinearMap) := by
  rw [nondegenerateChordEndpoints_iff_disjoint P hform i₀ i₁ h₀ h₁ hinj₀ hinj₁]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _hp
  have ha : Injective (chordTransportedTangentMap (I₀ := I₀) P i₀ p.1) :=
    (injective_mfderiv_chordFlow P hform 0 1 _).comp (hinj₀ p.1)
  have hb : Injective (chordTerminalTangentMap (I := I) (I₁ := I₁) i₁ p.2) := hinj₁ p.2
  apply (Submodule.isCompl_iff_disjoint _ _ ?_).symm
  rw [LinearMap.finrank_range_of_inj ha, LinearMap.finrank_range_of_inj hb, hdim]

end JainFirst.Floer.V4
