module

public import JainFirst.Native.StripAnalysis.StripCanonicalRelativeIndex
public import JainFirst.Pairwise.TrineSpatialMaslovPlaneFrames
public import JainFirst.Native.StripAnalysis.ConstantPrincipalFredholm
public import JainFirst.Native.StripAnalysis.StripLagrangianEdgeCorrection
public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Native.StripAnalysis.StripCanonicalCompatibleFrame

/-!
# The projected actual end estimates imply the normalized model is Fredholm

Smooth star projections give concrete spanning vectors on every compact-core
patch by projecting a fixed ambient basis. The decaying projection
transitions give genuine invertible frames on both ends. Consequently the
normalized Euclidean end model does not require Fredholmness as a separate
hypothesis once the trace projections and the actual transverse end
inverses have been checked.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Pt" => ℝ × ℝ
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Endo" V:max => V →L[ℝ] V
local notation "tail" d:max => (ite (d = true) (atTop : Filter ℝ) atBot)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every smooth orthogonal projection field gives actual smooth spanning
columns by applying it to every vector of one ambient finite basis. -/
theorem exists_trineSpatial_smoothSpanning_of_starProjection
    (P : ℝ → Submodule ℝ V) (hP : ContDiff ℝ ∞ (fun s ↦ (P s).starProjection)) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ℝ → ι → V),
      (∀ i, ContDiff ℝ ∞ (fun s ↦ q s i)) ∧ ∀ s, Submodule.span ℝ (range (q s)) = P s := by
  let k := finrank ℝ V
  let b := Module.finBasis ℝ V
  let q (s : ℝ) (i : Fin k) := (P s).starProjection (b i)
  refine ⟨Fin k, inferInstance, q, fun i ↦ hP.clm_apply contDiff_const, fun s ↦ ?_⟩
  let A := (P s).starProjection.toLinearMap
  change Submodule.span ℝ (range (A ∘ b)) = P s
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top]
  exact (P s).range_starProjection

/-- At the chosen weight, smooth actual trace projections with exponentially
decaying first jets and invertible end operators suffice for Fredholmness of
the completed constant-principal moving-boundary operator. -/
theorem trineSpatial_isFredholm_of_projectionDecay_and_endInverses
    (form : SymplecticForm V) (J : AlmostComplexStructure V)
    (hJ : form.Compatible J) (hMetric : ∀ x y, ⟪x, y⟫ = form x (J y))
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → Bool → Submodule ℝ V)
    (hP : ∀ j s, form.IsLagrangian (P j s)) (hQ : ∀ d j, form.IsLagrangian (Q d j))
    (hProj : ∀ j, ContDiff ℝ ∞ (fun s ↦ (P j s).starProjection))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    {κ : ℝ} (hκ : 0 < κ)
    (hTail : ∀ j d, ∃ M ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P j s).starProjection - (Q d j).starProjection‖ +
      ‖deriv (fun r ↦ (P j r).starProjection) s‖ ≤ M * Real.exp (-κ * |s|))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hInv : ∀ d, (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap
      δ (fun j _ ↦ Q d j) 4).IsInvertible) :
    (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P 4).IsFredholm := by
  classical
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  choose C R M hR hM hCS hSmall hDecay hComm hLag hEnd using fun j : Bool ↦
    exists_stripLagrangian_edgeCorrection hJ hMetric (P j) (fun d ↦ Q d j)
      (hP j) (fun d ↦ hQ d j) (hProj j) hκ (hTail j)
  let Q₀ (d : Bool) : StripTransverseModel V :=
    ⟨form, J, Q d false, Q d true, hJ, hQ d false, hQ d true, hTrans d⟩
  have hQ₀ (d : Bool) : (Q₀ d).planes = fun j _ ↦ Q d j := by
    funext j s
    cases j
    · exact (Q₀ d).planes_false s
    · exact (Q₀ d).planes_true s
  let J₀ := J.toLinearMap.toContinuousLinearMap
  let K := max (M false) (M true)
  have hK : 0 ≤ K := (hM false).trans (le_max_left _ _)
  have hKM (j : Bool) : M j ≤ K := by cases j; exact le_max_left _ _; exact le_max_right _ _
  obtain ⟨A, N, hN, hA, hAi, hB, hAJ, hEdge, hJet⟩ :=
    exists_stripEdgeGauge C hCS hSmall hκ hK
      (fun j s ↦ (hDecay j s).trans (mul_le_mul_of_nonneg_right (hKM j) (Real.exp_nonneg _)))
      J₀ hComm
  let B (z : Pt) := (A z).inverse
  let r := max (R false) (R true)
  have hr (j : Bool) : R j ≤ r := by cases j; exact le_max_left _ _; exact le_max_right _ _
  have hr₀ : 0 ≤ r := ((hR false).trans_le (hr false)).le
  have hAB (z : Pt) (x : V) : A z (B z x) = x :=
    DFunLike.congr_fun (hAi z).self_comp_inverse x
  have hBA (z : Pt) (x : V) : B z (A z x) = x :=
    DFunLike.congr_fun (hAi z).inverse_comp_self x
  let U (d : Bool) : Set Pt := if d then {z | r < z.1} else {z | z.1 < -r}
  have hU (d : Bool) : IsOpen (U d) := by
    cases d
    · exact isOpen_lt continuous_fst continuous_const
    · exact isOpen_lt continuous_const continuous_fst
  have hMap (d j : Bool) (s : ℝ) (hz : (s, if j then 1 else 0) ∈ U d) :
      (P j s).map (A (s, if j then 1 else 0)).toLinearMap = Q d j := by
    rw [hEdge]
    apply hEnd j d s
    cases d
    · exact (show s < -r from hz).le.trans (neg_le_neg (hr j))
    · exact (hr j).trans (show r < s from hz).le
  have ht (d j : Bool) (s : ℝ) (hz : (s, if j then 1 else 0) ∈ U d) :
      MapsTo (A (s, if j then 1 else 0)) (P j s) (Q d j) ∧
        MapsTo (B (s, if j then 1 else 0)) (Q d j) (P j s) := by
    let z : Pt := (s, if j then 1 else 0)
    have h := hMap d j s hz
    refine ⟨fun x hx ↦ h ▸ Submodule.mem_map_of_mem hx, ?_⟩
    intro x hx
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (h.symm ▸ hx)
    change A z y = x at he
    rw [← he, hBA]
    exact hy
  have hNormA (z : Pt) (hz : z ∈ closedStrip) : ‖A z‖ ≤ N :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A z))).trans (hJet z hz).1
  have hNormB (z : Pt) (hz : z ∈ closedStrip) : ‖B z‖ ≤ N :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ B z))).trans (hJet z hz).2.1
  have hDiffB (z : Pt) (hz : z ∈ closedStrip) :
      ‖fderiv ℝ B z‖ ≤ (N ^ 2 * N) * Real.exp (-κ * |z.1|) := by
    calc
      _ ≤ ‖B z‖ ^ 2 * ‖fderiv ℝ A z‖ :=
        norm_fderiv_clm_inverse_le A z (hA.differentiable (by simp) z) (hAi z)
      _ ≤ N ^ 2 * (N * Real.exp (-κ * |z.1|)) := by
        gcongr
        · exact hNormB z hz
        · exact (hJet z hz).2.2
      _ = _ := by ring
  let F (d : Bool) : StripTransverseLocalFrame P (Q₀ false).principal κ :=
    { model := Q₀ d
      region := U d
      regionOpen := hU d
      intoModel := A
      outOfModel := B
      intoSmooth := hA.contDiffOn
      outSmooth := hB.contDiffOn
      inverse := fun z _ ↦ ⟨hBA z, hAB z⟩
      principal := fun z _ v ↦ (hAJ z v).symm
      intoPlanes := fun s ↦ ⟨fun h ↦ (ht d false s h).1, fun h ↦ (ht d true s h).1⟩
      outPlanes := fun s ↦ ⟨fun h ↦ (ht d false s h).2, fun h ↦ (ht d true s h).2⟩
      bounded := ⟨N, hN, fun z hz ↦
        ⟨hNormA z (Ioo_subset_Icc_self hz.2), hNormB z (Ioo_subset_Icc_self hz.2)⟩⟩
      jetDecay := ⟨N + N ^ 2 * N, by positivity, fun z hz ↦ by
        have hclosed : z ∈ closedStrip := Ioo_subset_Icc_self hz.2
        constructor
        · exact ((hJet z hclosed).2.2).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (Real.exp_nonneg _))
        · exact (hDiffB z hclosed).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN)
            (Real.exp_nonneg _))⟩ }
  let M := constantStripJetSymbol J₀
  have hM : ∀ᵐ z ∂(volume.restrict openStrip), ∀ q : V × V × V,
      M z q = q.2.1 + (Q₀ false).principal z q.2.2 + (0 : Pt → Endo V) z q.1 := by
    filter_upwards [constantStripJetSymbol_ae J₀] with z hz q
    simpa only [M, Q₀, StripTransverseModel.principal, J₀, Pi.zero_apply, zero_apply, add_zero] using hz q
  have hI (d : Bool) : (stripConstantPrincipal ((Q₀ d).principal 0) δ (Q₀ d).planes 4).IsInvertible := by
    rw [hQ₀]
    exact hInv d
  have hF := isFredholm_stripJetOperator_of_constPrincipal_at_weight δ hδ (Q₀ false) P
    (fun _ ↦ 0) M hM continuousOn_const hκ
    ⟨0, le_rfl, fun _ _ ↦ by simp⟩ r hr₀ (F false) (F true)
    (fun _ hz ↦ hz) (fun _ hz ↦ hz) (hI false) (hI false) (hI true) (by
      intro j s _
      obtain ⟨ι, hi, q, hq, hSpan⟩ := exists_trineSpatial_smoothSpanning_of_starProjection (P j) (hProj j)
      exact ⟨ι, hi, univ, isOpen_univ, mem_univ s, q,
        (fun i ↦ (hq i).contDiffOn), fun t _ ↦ hP j t, fun t _ ↦ hSpan t⟩)
  have hEq : stripJetOperator δ P 4 M = stripConstantPrincipal J₀ δ P 4 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [stripJetOperator_ae δ P 4 M x, stripConstantPrincipal_ae J₀ δ P 4 x,
      constantStripJetSymbol_ae J₀] with z h₀ h₁ h₂
    exact h₀.trans ((h₂ (x.val z)).trans h₁.symm)
  exact hEq ▸ hF

/-- Actual normalized end models are obtained from the smooth/decaying
trace projections and the invertible computed endpoint models. -/
def trineSpatial_euclideanEndModel_of_projectionDecay_and_endInverses {n : ℕ}
    (form : SymplecticForm (H (n + 1))) (hform : ∀ x y, (inner ℂ x y).im = form x y)
    (P : Bool → ℝ → Submodule ℝ (H (n + 1))) (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
    (hP : ∀ j s, form.IsLagrangian (P j s)) (hQ : ∀ d j, form.IsLagrangian (Q d j))
    (hProj : ∀ j, ContDiff ℝ ∞ (fun s ↦ (P j s).starProjection))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    (κ : ℝ) (hκ : 0 < κ)
    (hTail : ∀ j d, ∃ M ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P j s).starProjection - (Q d j).starProjection‖ +
      ‖deriv (fun r ↦ (P j r).starProjection) s‖ ≤ M * Real.exp (-κ * |s|))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hInv : ∀ d, (stripConstantPrincipal (stripEuclideanPrincipal (n + 1))
      δ (fun j _ ↦ Q d j) 4).IsInvertible) :
    StripEuclideanEndModel form δ P Q :=
  ⟨hP, hProj, κ, hκ, hTail,
    trineSpatial_isFredholm_of_projectionDecay_and_endInverses form
      (AlmostComplexStructure.ofComplexModule (H (n + 1))) (trineMaslovStandard_compatible form hform)
      (fun x y ↦ (euclidean_compatible_metric form hform x y).symm) P Q hP hQ hProj hTrans hκ hTail δ hδ hInv⟩

end JainFirst.Pairwise.TrineAmbient
