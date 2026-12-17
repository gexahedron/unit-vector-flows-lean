module

public import JainFirst.Pairwise.CobordismFixedBoundaryFramedEndWeights
import all JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights

/-! Freezing the exact time-dependent operator at every physical chord
gives one inverse weight interval before all family parameters and frames. -/

public noncomputable section

open Manifold MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance familyEndWeightFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W} {u₀ : C(Square, M)}

local notation "Jet" => (E × E × E)
local notation "Symbol" => (Jet →L[ℝ] E)
local notation "Ch" => (HamiltonianChord A (range j₀) (range j₁))


local notation "Width" => Icc (0 : ℝ) 1
@[expose] def familyEndWeightModel (B : StripData form) (x : M) (t : ℝ) : E →L[ℝ] E :=
  (cobordismFixedBoundary_physicalEndpointComplex B x t).toLinearMap.toContinuousLinearMap
set_option quotPrecheck false in
local notation "Transverse" p:max q:max => IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
  (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)

/-- The chosen exact physical end operators do not change with the
relative parameter. The common spectral interval depends only on the
finite carrier and the original operators. -/
theorem exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {Λ D : Type} [Finite D] (family : Λ → StripData form)
    (p : D → N₀) (q : D → N₁) (hx : ∀ d, j₀ (p d) = j₁ (q d))
    (hTrans : ∀ d, Transverse (p d) (q d))
    (hFrozen : ∀ k d t, t ∈ Width →
      (family k).complexStructure.tangentEndomorphism (t,j₀ (p d)) =
        A.complexStructure.tangentEndomorphism (t,j₀ (p d))) :
    ∃ η > (0 : ℝ), ∀ d,
      let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ (p d) (q d)
      ∃ S : Lp Symbol ∞ ν, ∀ k,
        (∀ᵐ z ∂ν, ∀ v : Jet, S z v = v.2.1 + familyEndWeightModel (family k) (j₀ (p d)) z.2 v.2.2) ∧
        ∀ δ : ℝ, |δ| < η → (stripJetOperator δ P 4 S).IsInvertible ∧
          (stripConstantPrincipal (familyEndWeightModel (family k) (j₀ (p d)) 0) δ P 4).IsInvertible := by
  classical
  choose S hS η hη hInv using fun d : D ↦
    exists_cobordismFixedBoundary_physicalEndpointWeights hω hJ₀ hL₀ hL₁ (hx d) (hTrans d)
  let : Fintype D := Fintype.ofFinite D
  by_cases h : (Finset.univ : Finset D).Nonempty
  · let γ := Finset.univ.inf' h η
    refine ⟨γ,(Finset.lt_inf'_iff h).2 (fun d _ ↦ hη d),?_⟩
    intro d P
    refine ⟨S d,?_⟩
    intro k
    have hJ (t : ℝ) (ht : t ∈ Width) :
        familyEndWeightModel (family k) (j₀ (p d)) t = familyEndWeightModel A (j₀ (p d)) t := by
      apply ContinuousLinearMap.ext
      intro v
      change cobordismFixedBoundary_physicalEndpointComplex (family k) (j₀ (p d)) t v =
        cobordismFixedBoundary_physicalEndpointComplex A (j₀ (p d)) t v
      rw [fixedBoundaryPhysicalEnd_complex_apply, fixedBoundaryPhysicalEnd_complex_apply, hFrozen k d t ht]
    refine ⟨?_,?_⟩
    · filter_upwards [hS d,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzOpen
      rw [hJ z.2 (Ioo_subset_Icc_self hzOpen)]
      exact hz
    · intro δ hδ
      rw [hJ 0 (left_mem_Icc.mpr zero_le_one)]
      exact hInv d δ (hδ.trans_le (Finset.inf'_le η (Finset.mem_univ d)))
  · exact ⟨1,one_pos,fun d ↦ (h ⟨d,Finset.mem_univ d⟩).elim⟩

omit [FiniteDimensional ℝ W] in
/-- The same spectral interval transports into each actual physical
frame at every compatible family member, without any frame bound. -/
theorem exists_cobordismFixedBoundary_family_uniform_framedEndpointWeights
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {Λ D : Type} [Finite D] (family : Λ → StripData form)
    (p : D → N₀) (q : D → N₁) (hx : ∀ d, j₀ (p d) = j₁ (q d))
    (hTrans : ∀ d, Transverse (p d) (q d))
    (hFrozen : ∀ k d t, t ∈ Width →
      (family k).complexStructure.tangentEndomorphism (t,j₀ (p d)) =
        A.complexStructure.tangentEndomorphism (t,j₀ (p d))) :
    ∃ η > (0 : ℝ), ∀ k d {u₀ : C(Square, M)} (out : Bool) (F : CobordismFixedBoundaryAmbientFrame i u₀)
      (_hEnd : j₀ (p d) = u₀ (side out,mid)),
      let Q := cobordismFixedBoundary_framedEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) F out j₀ j₁ (p d) (q d)
      let J (t : ℝ) := (cobordismFixedBoundary_timeEndComplex (family k) F out t).toLinearMap.toContinuousLinearMap
      ∀ δ : ℝ, |δ| < η → ∃ S : Lp Symbol ∞ ν,
        (∀ᵐ z ∂ν, ∀ v : Jet, S z v = v.2.1 + J z.2 v.2.2) ∧
        (stripJetOperator δ Q 4 S).IsInvertible ∧ (stripConstantPrincipal (J 0) δ Q 4).IsInvertible := by
  obtain ⟨η,hη,hModel⟩ := exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights
    hω hJ₀ hL₀ hL₁ family p q hx hTrans hFrozen
  refine ⟨η,hη,?_⟩
  intro k d u₀ out F hEnd Q J δ hδ
  obtain ⟨S,hS⟩ := hModel d
  obtain ⟨hSym,hInv⟩ := hS k
  obtain ⟨hi,href⟩ := hInv δ hδ
  exact cobordismFixedBoundary_framedEndpointWeights_of_physical (A := family k) (j₀ := j₀) (j₁ := j₁)
    F out (p d) (q d) S δ (by rw [← hEnd]; exact hSym) hi (by rw [← hEnd]; exact href)

end JainFirst.Pairwise
