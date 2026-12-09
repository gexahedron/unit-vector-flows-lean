module

public import JainFirst.Pairwise.CobordismFixedBoundaryCommonEndJets
public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyCommonEndEnergy
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets
import all JainFirst.Pairwise.CobordismFixedBoundaryEndEnergy
import all JainFirst.Floer.StripDomain

/-! The exact fixed end neighborhoods give one weighted jet decay rate
before all family parameters and actual strips. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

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

/-- For this prescribed transverse zero-H end, one centered chart and one
positive rate work for all incident strips and all derivative orders. -/
theorem exists_cobordismFixedBoundary_family_common_actualExponentialEndJets
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {Λ : Type} (family : Λ → StripData form)
    (hZero : ∀ k t y, (family k).hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    {O : Set M} (hO : IsOpen O) (hxO : j₀ p ∈ O)
    (hFrozen : ∀ k t y, t ∈ Width → y ∈ O →
      (family k).complexStructure.tangentEndomorphism (t,y) =
        A.complexStructure.tangentEndomorphism (t,y))
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)) :
    let n := finrank ℝ B₀
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞),
      j₀ p ∈ ψ.source ∧ ψ (j₀ p) = 0 ∧ ∃ rate > (0 : ℝ),
        ∀ k {input output : HamiltonianChord (family k) (range j₀) (range j₁)}
          (u : Strip (family k) input output)
          (_h₀ : j₀ p = (if out then output else input).val chordStart) (k : ℕ),
          ∃ B ≥ (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
            ‖iteratedFDerivWithin ℝ k (ψ ∘ stripMap u.map) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  obtain ⟨ψ, P₁, K, α, c, hsrc₀, hzero₀, _, _, hSide₀, hSide₁, hdisj, hα, hc, hCommon⟩ :=
    exists_cobordismFixedBoundary_family_common_nativeEndEnergy hω hJ₀ hL₀ hL₁ family hZero out hxEq hO hxO hFrozen htrans
  let rate := α / 4
  have hRate : 0 < rate := div_pos hα (by norm_num)
  refine ⟨ψ, hsrc₀, hzero₀, rate, hRate, ?_⟩
  intro a₀ input output u h₀
  let x := (if out then output else input).val chordStart
  let v := stripMap u.map
  let e := stripSymplecticAreaDensity form v
  have h₁ : j₁ q = x := hxEq.symm.trans h₀
  obtain ⟨a, hmap₀, _, hcoe₀, hEnergy₀⟩ := hCommon a₀ u h₀
  have hsrc : x ∈ ψ.source := by simpa only [x, ← h₀] using hsrc₀
  have hzero : ψ x = 0 := by simpa only [x, ← h₀] using hzero₀
  let f := ψ ∘ v
  let X := cobordismFixedBoundary_endRay out
  let Q₀ := X a ×ˢ Width
  have hR₀ : UniqueDiffOn ℝ (X a) := by cases out <;> simp [X, cobordismFixedBoundary_endRay, uniqueDiffOn_Iic, uniqueDiffOn_Ici]
  have hQ₀ : UniqueDiffOn ℝ Q₀ := hR₀.prod uniqueDiffOn_Icc_zero_one
  have hQ₀sub : Q₀ ⊆ closedStrip := fun _ hz ↦ hz.2
  have hf₀ : ContDiffOn ℝ ∞ f Q₀ :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (u.smooth.mono hQ₀sub) hmap₀)
  obtain ⟨B₁, hB₁, hjet₁⟩ := exists_cobordismFixedBoundary_uniformChartJet hω.isNondegenerate hL₀ hL₁
    u (hZero a₀) out h₀ h₁ hsrc hzero 1
  obtain ⟨B₂, hB₂, hjet₂⟩ := exists_cobordismFixedBoundary_uniformChartJet hω.isNondegenerate hL₀ hL₁
    u (hZero a₀) out h₀ h₁ hsrc hzero 2
  have ha : ∀ᶠ s : ℝ in F out, if out then s < a else a < s := by
    cases out
    · exact eventually_gt_atTop a
    · exact eventually_lt_atBot a
  obtain ⟨b₀, _, hfar⟩ := fixedBoundaryWindow_tail_eventually_exists out ((ha.and hjet₁).and hjet₂)
  let b := if out then -b₀ else b₀
  have hb (s : ℝ) (hs : s ∈ X b) : s ∈ stripEndRay out b₀ := by cases out <;> exact hs
  have hTail (s : ℝ) (hs : s ∈ X b) : s ∈ X a := by
    have he := (hfar s (hb s hs)).1.1
    cases out <;> exact he.le
  have hba : b ∈ X a := hTail b (by cases out <;> simp [X, cobordismFixedBoundary_endRay])
  let Q := X b ×ˢ Width
  have hsub : Q ⊆ Q₀ := fun z hz ↦ ⟨hTail z.1 hz.1, hz.2⟩
  have hQ : UniqueDiffOn ℝ Q := by
    apply UniqueDiffOn.prod _ uniqueDiffOn_Icc_zero_one
    cases out <;> simp [X, cobordismFixedBoundary_endRay, uniqueDiffOn_Iic, uniqueDiffOn_Ici]
  have hf : ContDiffOn ℝ 2 f Q := (hf₀.mono hsub).of_le (by simp)
  have hs₀ (s : ℝ) (hs : s ∈ X b) : f (s, 0) ∈ boundaryPlane (finrank ℝ B₀) := by
    apply (hSide₀ (hmap₀ (hsub (show (s, (0 : ℝ)) ∈ Q from ⟨hs, by simp⟩)))).2
    simpa [v, stripMap, chordParameter, chordStart] using u.atLower (stripParameter s)
  have hs₁ (s : ℝ) (hs : s ∈ X b) : f (s, 1) ∈ P₁ := by
    apply (hSide₁ (hmap₀ (hsub (show (s, (1 : ℝ)) ∈ Q from ⟨hs, by simp⟩)))).2
    simpa [v, stripMap, chordParameter, chordFinish] using u.atUpper (stripParameter s)
  have hJ (k : ℕ) (z : Point) (hz : z ∈ Q) :
      iteratedFDerivWithin ℝ k f Q z = iteratedFDerivWithin ℝ k f S z := by
    have hN : X a ∈ 𝓝 z.1 := by
      have he := (hfar z.1 (hb z.1 hz.1)).1.1
      cases out
      · exact Ici_mem_nhds he
      · exact Iic_mem_nhds he
    have he : Q₀ =ᶠ[𝓝 z] S := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hN] with w hw
      exact ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨hw, h.2⟩⟩
    exact (iteratedFDerivWithin_subset hsub hQ hQ₀ (hf₀.of_le (by simp)) hz).trans
      (iteratedFDerivWithin_congr_set he k)
  have hjet (k : ℕ) (z : Point) (hz : z ∈ Q) : k = 1 ∨ k = 2 →
      ‖iteratedFDerivWithin ℝ k f Q z‖ ≤ if k = 1 then B₁ else B₂ := by
    intro hk
    rw [hJ k z hz]
    rcases hk with rfl | rfl
    · simpa only [ite_true] using (hfar z.1 (hb z.1 hz.1)).1.2 z.2 hz.2
    · simpa using (hfar z.1 (hb z.1 hz.1)).2 z.2 hz.2
  have hDer (z : Point) (hz : z ∈ Q) : fderivWithin ℝ f Q z = fderivWithin ℝ f Q₀ z := by
    exact (((hf₀.differentiableOn (by simp)) z (hsub hz)).hasFDerivWithinAt.mono hsub).fderivWithin (hQ z hz)
  have hcoe (z : Point) (hz : z ∈ Q) : c * ‖fderivWithin ℝ f Q z‖ ^ 2 ≤ e z := by
    rw [hDer z hz]
    exact hcoe₀ z (hsub hz)
  have hInt : IntegrableOn e Q := (integrableOn_cobordismFixedBoundary_area_of_zeroHamiltonian u (hZero a₀)).mono_set
    (hsub.trans hQ₀sub)
  let β := (∫ z in Q₀, e z) * Real.exp (-(α * |b - a|))
  have hQm : MeasurableSet Q₀ := by
    cases out
    · exact measurableSet_Ici.prod measurableSet_Icc
    · exact measurableSet_Iic.prod measurableSet_Icc
  have hβ : 0 ≤ β := mul_nonneg (setIntegral_nonneg hQm (fun z hz ↦ (by positivity : 0 ≤ c * ‖fderivWithin ℝ f Q₀ z‖ ^ 2).trans
    (hcoe₀ z hz))) (Real.exp_nonneg _)
  have hEnergy (s : ℝ) (hs : s ∈ X b) : (∫ z in X s ×ˢ Width, e z) ≤ β * Real.exp (-(α * |s - b|)) := by
    have H := hEnergy₀ s (hTail s hs)
    have hn : |s - a| = |s - b| + |b - a| := by
      cases out
      · have hb' : a ≤ b := hba
        have hs' : b ≤ s := hs
        rw [abs_of_nonneg (sub_nonneg.mpr (hb'.trans hs')), abs_of_nonneg (sub_nonneg.mpr hs'),
          abs_of_nonneg (sub_nonneg.mpr hb')]
        ring
      · have hb' : b ≤ a := hba
        have hs' : s ≤ b := hs
        rw [abs_of_nonpos (sub_nonpos.mpr (hs'.trans hb')), abs_of_nonpos (sub_nonpos.mpr hs'),
          abs_of_nonpos (sub_nonpos.mpr hb')]
        ring
    refine H.trans_eq ?_
    dsimp only [β]
    rw [mul_assoc, ← Real.exp_add, hn]
    congr 2
    ring
  obtain ⟨C, hC, hC1⟩ := exists_cobordismFixedBoundary_C1_of_endEnergy_and_uniformSecond hdisj out
    hα hc hβ hf hs₀ hs₁ hInt (fun z hz ↦ by simpa using hjet 1 z hz (Or.inl rfl))
    (fun z hz ↦ by simpa using hjet 2 z hz (Or.inr rfl)) hcoe hEnergy
  intro k
  exact exists_cobordismFixedBoundary_actualEndAllOrders hω.isNondegenerate hL₀ hL₁
    u (hZero a₀) out h₀ h₁ hsrc hzero hRate.le hC.le hC1 k

/-- The common true end rate also works in every original smooth ambient
readout. The chart and exponent are independent of the particular strip. -/
theorem exists_cobordismFixedBoundary_family_common_actualEndReadoutJets
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {Λ : Type} (family : Λ → StripData form)
    (hZero : ∀ k t y, (family k).hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    {O : Set M} (hO : IsOpen O) (hxO : j₀ p ∈ O)
    (hFrozen : ∀ k t y, t ∈ Width → y ∈ O →
      (family k).complexStructure.tangentEndomorphism (t,y) =
        A.complexStructure.tangentEndomorphism (t,y))
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)) :
    ∃ rate > (0 : ℝ),
      ∀ k {input output : HamiltonianChord (family k) (range j₀) (range j₁)}
        (u : Strip (family k) input output)
        (_h₀ : j₀ p = (if out then output else input).val chordStart),
        CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
          ((if out then output else input).val chordStart) out rate := by
  obtain ⟨ψ, hx, hzero, r, hr, hJets⟩ :=
    exists_cobordismFixedBoundary_family_common_actualExponentialEndJets hω hJ₀ hL₀ hL₁ family hZero out hxEq hO hxO hFrozen htrans
  refine ⟨r, hr, ?_⟩
  intro a₀ input output u h₀ W _ _ ι hι k
  have hS : closedStrip = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦
    ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hsrc : (if out then output else input).val chordStart ∈ ψ.source := h₀ ▸ hx
  have hcenter : ψ ((if out then output else input).val chordStart) = 0 := h₀ ▸ hzero
  have hs := exists_cobordismFixedBoundary_centeredReadoutJets (ψ := ψ) ι hι hsrc hcenter
    (u.smooth.mono (fun _ hz ↦ hz.2)) out (cobordismFixedBoundary_tendsto_actualEnd u (hZero a₀) out)
    hr.le (Subset.rfl : Width ⊆ Width) k (fun i _ ↦ hJets a₀ u h₀ i)
  rw [hS]
  exact hs

end JainFirst.Pairwise
