module

public import JainFirst.Pairwise.CobordismFixedBoundaryEndWeightTransport
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndInverse
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteEndRate
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEndInverse
import all JainFirst.Native.BlockF2CompatibleStripInverse

/-!
# Allowed weights of the actual zero-H physical endpoints

Both the full time-dependent principal and a constant compatible core
reference have positive inverse intervals in the original tangent
fibre of each transverse chord. Their finite minimum does not make
any use of a choice of strip, strip frame or compact core.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal exists_smallWeight_stripConstantPrincipal_isInvertible)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "Endo" => (E →L[ℝ] E)
local notation "Jet" => (E × E × E)
local notation "Symbol" => (Jet →L[ℝ] E)
local notation "Ch" => (HamiltonianChord A (range j₀) (range j₁))

/-- The actual, not transported, tangent time path based at a fixed
physical zero-H intersection. -/
def cobordismFixedBoundary_physicalEndpointComplex (A : StripData form) (x : M) (t : ℝ) :
    AlmostComplexStructure E :=
  (A.complexStructure.freezeSmooth t).almostComplexStructureAt x

/-- The original embedded tangent ranges at a fixed transverse endpoint. -/
def cobordismFixedBoundary_physicalEndpointPlanes (j₀ : N₀ → M) (j₁ : N₁ → M)
    (p : N₀) (q : N₁) (b : Bool) (_ : ℝ) : Submodule ℝ E :=
  if b = true then (mfderiv I₁ I j₁ q).range else (mfderiv I₀ I j₀ p).range

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem fixedBoundaryPhysicalEnd_frozen_apply (A : StripData form) (x : M) (t : ℝ)
    (v : TangentSpace I x) :
    (A.complexStructure.freezeSmooth t).almostComplexStructureAt x v =
      A.complexStructure.tangentEndomorphism (t, x) v := by
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  change ((A.complexStructure.freezeSmooth t).toEndomorphism x) v = _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact A.complexStructure.freeze_apply t x v

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem fixedBoundaryPhysicalEnd_complex_apply (A : StripData form) (x : M) (t : ℝ) (v : E) :
    cobordismFixedBoundary_physicalEndpointComplex A x t v =
      A.complexStructure.tangentEndomorphism (t, x) v := by
  exact fixedBoundaryPhysicalEnd_frozen_apply A x t v

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem fixedBoundaryPhysicalEnd_compatible (hσ : form.IsNondegenerate)
    (A : StripData form) (x : M) (t : ℝ) :
    @SymplecticForm.Compatible E _ _ (hσ.symplecticFormAt x)
      (cobordismFixedBoundary_physicalEndpointComplex A x t) := by
  let J := (A.complexStructure.freezeSmooth t).almostComplexStructureAt x
  have hJ (v : TangentSpace I x) : J v = A.complexStructure.tangentEndomorphism (t, x) v :=
    fixedBoundaryPhysicalEnd_frozen_apply A x t v
  have H : (hσ.symplecticFormAt x).Compatible J := by
    refine ((hσ.symplecticFormAt x).compatible_iff J).mpr
      ⟨((hσ.symplecticFormAt x).invariant_iff J).mpr ?_, ?_⟩
    · intro v w
      rw [hJ, hJ, hσ.symplecticFormAt_apply, hσ.symplecticFormAt_apply]
      exact A.invariant t x v w
    · intro v hv
      rw [hJ, hσ.symplecticFormAt_apply]
      exact A.tame t x v hv
  exact H

private theorem fixedBoundaryPhysicalEnd_contDiff_of_chart
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {x : M} (hx : x ∈ ψ.source) :
    ContDiff ℝ ∞ (fun t ↦
      (cobordismFixedBoundary_physicalEndpointComplex A x t).toLinearMap.toContinuousLinearMap) := by
  let a : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ψ x
  let b : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) I ψ.symm (ψ x)
  let J (t : ℝ) := cobordismFixedBoundary_endComplex A ψ (t, ψ x)
  have hJ : ContDiff ℝ ∞ J := by
    refine contDiffOn_univ.mp ((contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn ?_)
    exact fun _ _ ↦ ⟨mem_univ _, ψ.map_source hx⟩
  have he (t : ℝ) :
      (cobordismFixedBoundary_physicalEndpointComplex A x t).toLinearMap.toContinuousLinearMap =
        b.comp ((J t).comp a) := by
    ext1 v
    change cobordismFixedBoundary_physicalEndpointComplex A x t v = b (J t (a v))
    rw [fixedBoundaryPhysicalEnd_complex_apply A x t v,
      show J t (a v) = a (A.complexStructure.tangentEndomorphism (t, x) v) from
        cobordismFixedBoundary_endComplex_derivative (A := A) ψ t hx v]
    exact (ψ.mfderiv_symm_apply_mfderiv_apply (by simp) hx _).symm
  have hb : ContDiff ℝ ∞ (fun _ : ℝ ↦ b) := contDiff_const
  have ha : ContDiff ℝ ∞ (fun _ : ℝ ↦ a) := contDiff_const
  simpa only [he] using hb.clm_comp (hJ.clm_comp ha)

set_option quotPrecheck false in
local notation "Transverse" p:max q:max => IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
  (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)

/-- A positive two-sided allowable weight interval exists for both exact
model operators at the physical transverse intersection, independent of
any strip or transported fibre frame. -/
theorem exists_cobordismFixedBoundary_physicalEndpointWeights
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {p : N₀} {q : N₁} (hx : j₀ p = j₁ q) (hTrans : Transverse p q) :
    let J (t : ℝ) := (cobordismFixedBoundary_physicalEndpointComplex A (j₀ p) t).toLinearMap.toContinuousLinearMap
    let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ p q
    ∃ (M : Lp Symbol ∞ ν), (∀ᵐ z ∂ν, ∀ v : Jet, M z v = v.2.1 + J z.2 v.2.2) ∧
      ∃ η > (0 : ℝ), ∀ δ : ℝ, |δ| < η →
        (stripJetOperator δ P 4 M).IsInvertible ∧ (stripConstantPrincipal (J 0) δ P 4).IsInvertible := by
  let σ : SymplecticForm E := hω.isNondegenerate.symplecticFormAt (j₀ p)
  let J := cobordismFixedBoundary_physicalEndpointComplex A (j₀ p)
  have hComp (t : ℝ) : σ.Compatible (J t) :=
    fixedBoundaryPhysicalEnd_compatible hω.isNondegenerate A (j₀ p) t
  obtain ⟨ψ, _, hsrc, _⟩ :=
    exists_stripEndDarbouxChart hω hJ₀ hL₀ hL₁ hx hTrans
  have hJc : ContinuousOn (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width :=
    (fixedBoundaryPhysicalEnd_contDiff_of_chart (A := A) ψ hsrc).continuous.continuousOn
  have hl : σ.IsLagrangian (mfderiv I₀ I j₀ p).range := by
    exact hω.isNondegenerate.isLagrangianMap_iff_forall.1 hL₀.isLagrangianMap p
  have hu : σ.IsLagrangian (mfderiv I₁ I j₁ q).range := by
    change (hω.isNondegenerate.symplecticFormAt (j₀ p)).IsLagrangian _
    rw [hx]
    exact hω.isNondegenerate.isLagrangianMap_iff_forall.1 hL₁.isLagrangianMap q
  have hd : Disjoint (mfderiv I₀ I j₀ p).range (mfderiv I₁ I j₁ q).range := hTrans.disjoint
  obtain ⟨M, hM, η₁, hη₁, hInv₁⟩ :=
    exists_cobordismFixedBoundary_timeEndInvertible σ J (fun t _ ↦ hComp t) hJc hl hu hd
  obtain ⟨η₀, hη₀, hInv₀⟩ := exists_smallWeight_stripConstantPrincipal_isInvertible (hComp 0) hl hu hd
  refine ⟨M, hM, min η₁ η₀, lt_min hη₁ hη₀, fun δ hδ ↦
    ⟨hInv₁ δ (hδ.trans_le (min_le_left _ _)), hInv₀ δ (hδ.trans_le (min_le_right _ _))⟩⟩

/-- The true finite chord carrier chooses a single inverse interval
before the physical ends, strip, or any of its later fibre frames. -/
theorem exists_cobordismFixedBoundary_finite_physicalEndpointWeights
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (hFinite : Finite Ch)
    (hTrans : ∀ (g : Ch) (p : N₀) (q : N₁),
      j₀ p = g.val chordStart → j₁ q = g.val chordStart → Transverse p q) :
    ∃ η > (0 : ℝ), ∀ (g : Ch) {p : N₀} {q : N₁}
      (_hp : j₀ p = g.val chordStart) (_hq : j₁ q = g.val chordStart),
      let J (t : ℝ) := (cobordismFixedBoundary_physicalEndpointComplex A (g.val chordStart) t).toLinearMap.toContinuousLinearMap
      let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ p q
      ∃ (M : Lp Symbol ∞ ν), (∀ᵐ z ∂ν, ∀ v : Jet, M z v = v.2.1 + J z.2 v.2.2) ∧
        ∀ δ : ℝ, |δ| < η →
          (stripJetOperator δ P 4 M).IsInvertible ∧ (stripConstantPrincipal (J 0) δ P 4).IsInvertible := by
  classical
  have h₀ (g : Ch) : ∃ p, j₀ p = g.val chordStart := g.property.1
  have h₁ (g : Ch) : ∃ q, j₁ q = g.val chordStart := by
    obtain ⟨q, hq⟩ := g.property.2.1
    exact ⟨q, hq.trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g chordFinish)⟩
  choose p hp using h₀
  choose q hq using h₁
  choose S hS r hr hInv using fun g : Ch ↦
    exists_cobordismFixedBoundary_physicalEndpointWeights hω hJ₀ hL₀ hL₁
      ((hp g).trans (hq g).symm) (hTrans g (p g) (q g) (hp g) (hq g))
  let : Finite Ch := hFinite
  let : Fintype Ch := Fintype.ofFinite Ch
  by_cases h : (Finset.univ : Finset Ch).Nonempty
  · let η := Finset.univ.inf' h r
    refine ⟨η, (Finset.lt_inf'_iff h).2 (fun g _ ↦ hr g), ?_⟩
    intro g a b ha hb
    have ha' : p g = a := hL₀.isSmoothEmbedding.isEmbedding.injective ((hp g).trans ha.symm)
    have hb' : q g = b := hL₁.isSmoothEmbedding.isEmbedding.injective ((hq g).trans hb.symm)
    refine ⟨S g, ?_, ?_⟩
    · simpa only [hp g] using hS g
    · intro δ hδ
      rw [← ha', ← hb', ← hp g]
      exact hInv g δ (hδ.trans_le (Finset.inf'_le r (Finset.mem_univ g)))
  · exact ⟨1, one_pos, fun g ↦ (h ⟨g, Finset.mem_univ g⟩).elim⟩

end JainFirst.Pairwise
