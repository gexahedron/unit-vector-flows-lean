module

public import JainFirst.TransverseCornerCoordinates
public import JainFirst.StripGluingSobolev
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import all JainFirst.StripGluingSobolev

/-!
# Bounded corner coordinates on the completed strip domain

A constant bounded fibre equivalence carries the existing strip Sobolev completion
with boundary planes `(F₀,F₁)` onto the completion with the image planes. This acts
on all three jet components and has a bounded inverse. The result is on the actual
completion, rather than just on smooth representatives or fibre norms.

Combining this construction with the unitary coordinates for a transverse pair
produces bounded tangent corner coordinates for both transverse intersection ends
and transported chord endpoints. This does not perform half-disc excision.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} {W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def jetCoordinates (e : V ≃L[ℝ] W) : (V × V × V) ≃L[ℝ] (W × W × W) :=
  e.prodCongr (e.prodCongr e)

private theorem jet_comp_coordinates (e : V ≃L[ℝ] W) {ξ : ℝ × ℝ → V}
    (hξ : Differentiable ℝ ξ) (z : ℝ × ℝ) :
    jet (e ∘ ξ) z = jetCoordinates e (jet ξ z) := by
  have hd : fderiv ℝ (e ∘ ξ) z = e.toContinuousLinearMap.comp (fderiv ℝ ξ z) := by
    simpa only [ContinuousLinearEquiv.coe_coe] using
      e.toContinuousLinearMap.fderiv_comp_left (hξ z)
  rw [jet_apply, jet_apply, hd]
  rfl

private def testCoordinates (e : V ≃L[ℝ] W)
    {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}
    (h₀ : F₀.map e.toLinearEquiv.toLinearMap = G₀)
    (h₁ : F₁.map e.toLinearEquiv.toLinearMap = G₁)
    (ξ : testSection F₀ F₁) : testSection G₀ G₁ := by
  refine ⟨e ∘ ξ, ?_⟩
  obtain ⟨hξ, hξ₀, hξ₁, R, hR⟩ := mem_testSection_iff.1 ξ.2
  refine mem_testSection_iff.2 ⟨e.toContinuousLinearMap.contDiff.comp hξ,
    fun s ↦ ?_, fun s ↦ ?_, R, fun s t hs ↦ ?_⟩
  · rw [← h₀]
    exact ⟨(ξ : ℝ × ℝ → V) (s, 0), hξ₀ s, rfl⟩
  · rw [← h₁]
    exact ⟨(ξ : ℝ × ℝ → V) (s, 1), hξ₁ s, rfl⟩
  · simp [hR s t hs]

private theorem testJet_coordinates (e : V ≃L[ℝ] W)
    {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}
    (h₀ : F₀.map e.toLinearEquiv.toLinearMap = G₀)
    (h₁ : F₁.map e.toLinearEquiv.toLinearMap = G₁) (ξ : testSection F₀ F₁) :
    StripGluing.Sobolev.testJet G₀ G₁ p (testCoordinates e h₀ h₁ ξ) =
      (jetCoordinates e).toContinuousLinearMap.compLpL p stripMeasure
        (StripGluing.Sobolev.testJet F₀ F₁ p ξ) := by
  apply Lp.ext
  filter_upwards [StripGluing.Sobolev.testJet_ae G₀ G₁ p (testCoordinates e h₀ h₁ ξ),
    (jetCoordinates e).toContinuousLinearMap.coeFn_compLpL
      (StripGluing.Sobolev.testJet F₀ F₁ p ξ),
    StripGluing.Sobolev.testJet_ae F₀ F₁ p ξ] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  exact jet_comp_coordinates e
    ((contDiff_one_of_mem_testSection ξ.2).differentiable one_ne_zero) z

private theorem coordinates_mem (e : V ≃L[ℝ] W)
    {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}
    (h₀ : F₀.map e.toLinearEquiv.toLinearMap = G₀)
    (h₁ : F₁.map e.toLinearEquiv.toLinearMap = G₁)
    (x : StripGluing.Sobolev.W1p F₀ F₁ p) :
    (jetCoordinates e).toContinuousLinearMap.compLpL p stripMeasure x.1 ∈
      StripGluing.Sobolev.W1p G₀ G₁ p := by
  apply StripGluing.Sobolev.subset_of_isClosed F₀ F₁ p
    ((StripGluing.Sobolev.isClosed_W1p G₀ G₁ p).preimage
      ((jetCoordinates e).toContinuousLinearMap.compLpL p stripMeasure).continuous)
    ?_ x.2
  rintro _ ⟨ξ, rfl⟩
  change (jetCoordinates e).toContinuousLinearMap.compLpL p stripMeasure
    (StripGluing.Sobolev.testJet F₀ F₁ p ξ) ∈ StripGluing.Sobolev.W1p G₀ G₁ p
  rw [← testJet_coordinates e h₀ h₁ ξ]
  exact StripGluing.Sobolev.testJet_mem G₀ G₁ p _

/-- Constant fibre coordinates act boundedly on the completed boundary jet domain. -/
def stripCoordinates (e : V ≃L[ℝ] W)
    {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}
    (h₀ : F₀.map e.toLinearEquiv.toLinearMap = G₀)
    (h₁ : F₁.map e.toLinearEquiv.toLinearMap = G₁) :
    StripGluing.Sobolev.W1p F₀ F₁ p →L[ℝ] StripGluing.Sobolev.W1p G₀ G₁ p :=
  (((jetCoordinates e).toContinuousLinearMap.compLpL p stripMeasure).comp
    (StripGluing.Sobolev.W1p F₀ F₁ p).subtypeL).codRestrict _ (coordinates_mem e h₀ h₁)

/-- The bounded completed coordinate map acts on values and both weak derivatives. -/
theorem stripCoordinates_ae (e : V ≃L[ℝ] W)
    {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}
    (h₀ : F₀.map e.toLinearEquiv.toLinearMap = G₀)
    (h₁ : F₁.map e.toLinearEquiv.toLinearMap = G₁)
    (x : StripGluing.Sobolev.W1p F₀ F₁ p) :
    (stripCoordinates e h₀ h₁ x).1 =ᵐ[stripMeasure]
      fun z ↦ (e (x.1 z).1, e (x.1 z).2.1, e (x.1 z).2.2) := by
  exact (jetCoordinates e).toContinuousLinearMap.coeFn_compLpL x.1

private theorem stripCoordinates_inverse (e : V ≃L[ℝ] W)
    {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}
    (h₀ : F₀.map e.toLinearEquiv.toLinearMap = G₀)
    (h₁ : F₁.map e.toLinearEquiv.toLinearMap = G₁)
    (h₀' : G₀.map e.symm.toLinearEquiv.toLinearMap = F₀)
    (h₁' : G₁.map e.symm.toLinearEquiv.toLinearMap = F₁)
    (x : StripGluing.Sobolev.W1p F₀ F₁ p) :
    stripCoordinates e.symm h₀' h₁' (stripCoordinates e h₀ h₁ x) = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [stripCoordinates_ae e.symm h₀' h₁' (stripCoordinates e h₀ h₁ x),
    stripCoordinates_ae e h₀ h₁ x] with z hz hy
  rw [hz, hy]
  simp

/-- The completed strip coordinates have the actual bounded inverse induced by the fibre inverse. -/
def stripCoordinatesEquiv (e : V ≃L[ℝ] W)
    {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}
    (h₀ : F₀.map e.toLinearEquiv.toLinearMap = G₀)
    (h₁ : F₁.map e.toLinearEquiv.toLinearMap = G₁) :
    StripGluing.Sobolev.W1p F₀ F₁ p ≃L[ℝ] StripGluing.Sobolev.W1p G₀ G₁ p := by
  have h₀' := (Submodule.map_symm_eq_iff e.toLinearEquiv).2 h₀
  have h₁' := (Submodule.map_symm_eq_iff e.toLinearEquiv).2 h₁
  exact
    { toLinearEquiv :=
        { (stripCoordinates e h₀ h₁).toLinearMap with
          invFun := stripCoordinates e.symm h₀' h₁'
          left_inv := stripCoordinates_inverse e h₀ h₁ h₀' h₁'
          right_inv := stripCoordinates_inverse e.symm h₀' h₁' h₀ h₁ }
      continuous_toFun := (stripCoordinates e h₀ h₁).continuous
      continuous_invFun := (stripCoordinates e.symm h₀' h₁').continuous }

/-- Transverse Lagrangian corner coordinates extend to bounded equivalences of the existing
strip Sobolev domains, for every admissible exponent. -/
theorem exists_transverse_corner_strip_coordinates
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {L₀ L₁ : Submodule ℝ E}
    (h₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (h₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (hiso₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, (inner ℂ v w).im = 0)
    (hiso₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, (inner ℂ v w).im = 0)
    (htrans : Disjoint L₀ L₁) :
    ∃ S : Matrix (Fin (Module.finrank ℝ L₀)) (Fin (Module.finrank ℝ L₀)) ℝ,
      S.IsSymm ∧ Nonempty (StripGluing.Sobolev.W1p L₀ L₁ p ≃L[ℝ]
        StripGluing.Sobolev.W1p (realSubspace (Fin (Module.finrank ℝ L₀)))
          S.lagrangianChart p) := by
  obtain ⟨e, S, hS, he₀, he₁⟩ :=
    exists_transverse_corner_coordinates h₀ h₁ hiso₀ hiso₁ htrans
  have heR : (e.toContinuousLinearEquiv.restrictScalars' ℝ).toLinearEquiv.toLinearMap =
      (e.toLinearEquiv.restrictScalars ℝ).toLinearMap := by
    ext v
    simp
  refine ⟨S, hS, ⟨stripCoordinatesEquiv (e.toContinuousLinearEquiv.restrictScalars' ℝ)
    ?_ ?_⟩⟩
  · rw [heR]
    exact he₀
  · rw [heR]
    exact he₁

end JainFirst.CornerCap
