module

public import JainFirst.Native.StripAnalysis.StripLagrangianEdgeCorrection
public import JainFirst.Native.StripAnalysis.StripConstantGaugeIndex
import all JainFirst.Floer.Strip

/-!
# Freeze the two actual strip boundary planes on each end

The gauge transports the original weighted raw jets and changes the constant-principal CR equation
by its compact (C^1)-decaying derivative. The transformed boundaries stay Lagrangian.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SymplecticForm V} {J : AlmostComplexStructure V}

local notation "Pt" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Freeze the two literal boundaries by a complex gauge and retain its exponential
convergence to the identity on both boundary edges. The norm bound also lets the
edge gauge deform to the identity through complex isomorphisms. -/
theorem exists_fredholm_stripFrozenBoundary_index_with_edge_homotopy
    (hJ : form.Compatible J) (hMetric : ∀ v w : V, ⟪v, w⟫ = form v (J w))
    (P : PlaneField) (Q : Bool → Bool → Submodule ℝ V)
    (hP : ∀ b s, form.IsLagrangian (P b s)) (hQ : ∀ d b, form.IsLagrangian (Q d b))
    (hProj : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection))
    {κ : ℝ} (hκ : 0 < κ)
    (hTail : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hFred : (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P 4).IsFredholm) :
    ∃ (P' : PlaneField) (A : Pt → Endomorphism) (R : ℝ), 0 < R ∧
      ContDiff ℝ ∞ A ∧ (∀ z, (A z).IsInvertible) ∧
      (∀ (b : Bool) s, P' b s = (P b s).map (A (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b s, form.IsLagrangian (P' b s)) ∧
      (∀ (b d : Bool) s, (if d then R ≤ s else s ≤ -R) → P' b s = Q d b) ∧
      (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P' 4).IsFredholm ∧
      (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P' 4).index =
        (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P 4).index ∧
      (∀ z v, A z (J v) = J (A z v)) ∧
      (∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ 1 / 2) ∧
      ∃ C ≥ (0 : ℝ), ∀ (b : Bool) s,
        ‖A (s, if b then 1 else 0) - 1‖ ≤ C * Real.exp (-κ * |s|) := by
  classical
  choose C R M hR hM hCS hSmall hDecay hComm hLag hEnd using fun b : Bool ↦
    exists_stripLagrangian_edgeCorrection hJ hMetric (P b) (fun d ↦ Q d b)
      (hP b) (fun d ↦ hQ d b) (hProj b) hκ (hTail b)
  let K := max (M false) (M true)
  have hK : 0 ≤ K := (hM false).trans (le_max_left _ _)
  have hKM (b : Bool) : M b ≤ K := by cases b; exact le_max_left _ _; exact le_max_right _ _
  let J₀ := J.toLinearMap.toContinuousLinearMap
  obtain ⟨A, N, hN, hA, hInv, hB, hAJ, hEdge, hJet⟩ :=
    exists_stripEdgeGauge C hCS hSmall hκ hK
      (fun b s ↦ (hDecay b s).trans (mul_le_mul_of_nonneg_right (hKM b) (Real.exp_nonneg _)))
      J₀ hComm
  let P' (b : Bool) (s : ℝ) : Submodule ℝ V :=
    (P b s).map (A (s, if b then 1 else 0)).toLinearMap
  let B (z : Pt) := (A z).inverse
  let r := max (R false) (R true)
  have hr (b : Bool) : R b ≤ r := by cases b; exact le_max_left _ _; exact le_max_right _ _
  have hAB (z : Pt) (x : V) : A z (B z x) = x :=
    DFunLike.congr_fun (hInv z).self_comp_inverse x
  have hBA (z : Pt) (x : V) : B z (A z x) = x :=
    DFunLike.congr_fun (hInv z).inverse_comp_self x
  have hMaps (b : Bool) (s : ℝ) :
      MapsTo (A (s, if b then 1 else 0)) (P b s) (P' b s) ∧
      MapsTo (B (s, if b then 1 else 0)) (P' b s) (P b s) := by
    let z : Pt := (s, if b then 1 else 0)
    refine ⟨fun v hv ↦ Submodule.mem_map_of_mem hv, ?_⟩
    intro v hv
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hv
    change A z w = v at hwv
    change B z v ∈ P b s
    rw [← hwv, hBA]
    exact hw
  refine ⟨P', A, r, (hR false).trans_le (le_max_left _ _), hA, hInv, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro b s
    dsimp only [P']
    rw [hEdge b s]
    exact hLag b s
  · intro b d s hs
    dsimp only [P']
    rw [hEdge b s]
    apply hEnd b d s
    cases d
    · exact hs.trans (neg_le_neg (hr b))
    · exact (hr b).trans hs
  · have hSub : Floer.openStrip ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
    have h := fredholm_index_stripConstantPrincipal_of_decayingGauge δ hδ P P' J₀ A B hA hB
      (fun z _ ↦ hAB z) (fun z _ ↦ hBA z) (fun z _ v ↦ (hAJ z v).symm)
      (fun s ↦ ⟨(hMaps false s).1, (hMaps true s).1⟩)
      (fun s ↦ ⟨(hMaps false s).2, (hMaps true s).2⟩)
      N N (fun z hz ↦ (hJet z (hSub hz)).1)
      (fun z hz ↦ (hJet z (hSub hz)).2.1)
      hκ hN (fun z hz ↦ (hJet z (hSub hz)).2.2) hFred
    refine ⟨h.1, h.2, hAJ, ?_, K, hK, ?_⟩
    · intro b s
      rw [hEdge b s, show 1 + C b s - 1 = C b s by abel]
      exact hSmall b s
    · intro b s
      rw [hEdge b s, show 1 + C b s - 1 = C b s by abel]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans
        ((hDecay b s).trans (mul_le_mul_of_nonneg_right (hKM b) (Real.exp_nonneg _)))

/-- Freeze both literal boundaries with an index-preserving gauge converging
exponentially to the identity on the boundary edges. -/
theorem exists_fredholm_stripFrozenBoundary_index_with_asymptoticGauge
    (hJ : form.Compatible J) (hMetric : ∀ v w : V, ⟪v, w⟫ = form v (J w))
    (P : PlaneField) (Q : Bool → Bool → Submodule ℝ V)
    (hP : ∀ b s, form.IsLagrangian (P b s)) (hQ : ∀ d b, form.IsLagrangian (Q d b))
    (hProj : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection))
    {κ : ℝ} (hκ : 0 < κ)
    (hTail : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hFred : (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P 4).IsFredholm) :
    ∃ (P' : PlaneField) (A : Pt → Endomorphism) (R : ℝ), 0 < R ∧
      ContDiff ℝ ∞ A ∧ (∀ z, (A z).IsInvertible) ∧
      (∀ (b : Bool) s, P' b s = (P b s).map (A (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b s, form.IsLagrangian (P' b s)) ∧
      (∀ (b d : Bool) s, (if d then R ≤ s else s ≤ -R) → P' b s = Q d b) ∧
      (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P' 4).IsFredholm ∧
      (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P' 4).index =
        (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P 4).index ∧
      ∃ C ≥ (0 : ℝ), ∀ (b : Bool) s,
        ‖A (s, if b then 1 else 0) - 1‖ ≤ C * Real.exp (-κ * |s|) := by
  obtain ⟨P', A, R, hR, hA, hInv, hPlane, hLag, hEnd, hFred', hI, _, _, hDecay⟩ :=
    exists_fredholm_stripFrozenBoundary_index_with_edge_homotopy hJ hMetric P Q hP hQ hProj hκ
      hTail δ hδ hFred
  exact ⟨P', A, R, hR, hA, hInv, hPlane, hLag, hEnd, hFred', hI, hDecay⟩

/-- An actual moving Lagrangian boundary can be made constant at the two limiting
transverse models without changing the Fredholm index of its literal (W^{1,4}) completion. -/
theorem exists_fredholm_stripFrozenBoundary_index
    (hJ : form.Compatible J) (hMetric : ∀ v w : V, ⟪v, w⟫ = form v (J w))
    (P : PlaneField) (Q : Bool → Bool → Submodule ℝ V)
    (hP : ∀ b s, form.IsLagrangian (P b s)) (hQ : ∀ d b, form.IsLagrangian (Q d b))
    (hProj : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection))
    {κ : ℝ} (hκ : 0 < κ)
    (hTail : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hFred : (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P 4).IsFredholm) :
    ∃ (P' : PlaneField) (A : Pt → Endomorphism) (R : ℝ), 0 < R ∧
      ContDiff ℝ ∞ A ∧ (∀ z, (A z).IsInvertible) ∧
      (∀ (b : Bool) s, P' b s = (P b s).map (A (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b s, form.IsLagrangian (P' b s)) ∧
      (∀ (b d : Bool) s, (if d then R ≤ s else s ≤ -R) → P' b s = Q d b) ∧
      (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P' 4).IsFredholm ∧
      (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P' 4).index =
        (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P 4).index := by
  obtain ⟨P', A, R, hR, hA, hInv, hPlane, hLag, hEnd, hFred', hI, _⟩ :=
    exists_fredholm_stripFrozenBoundary_index_with_asymptoticGauge hJ hMetric P Q hP hQ hProj hκ hTail δ hδ hFred
  exact ⟨P', A, R, hR, hA, hInv, hPlane, hLag, hEnd, hFred', hI⟩

end JainFirst.Native.StripAnalysis

