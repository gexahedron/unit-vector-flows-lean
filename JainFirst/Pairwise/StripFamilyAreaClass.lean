module

public import JainFirst.Pairwise.StripFamilyCaps
public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction
public import JainFirst.Pairwise.StripFullWindowArea
import all JainFirst.StripRelativeClassSmooth
import all JainFirst.RelativeEvaluation

/-!
# Physical strip area with one native smooth model per boundary

The actual capped-square integral is evaluated using the actual model of
its lower label and the actual model of its upper label separately. The
smooth-chain normalization of AreaFamily proves the area identity. No cap
class or area-limit equality is supplied as a premise.

The endpoint charts below remain explicit geometric hypotheses. This
module does not claim their existence for arbitrary degenerate graph ends.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Simplicial Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Extraction.EnergyArea

open JainFirst.PolygonClass

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  (L : Fin 2 → Set M) {F H' : Fin 2 → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] [∀ j, TopologicalSpace (H' j)]
  (I' : ∀ j, ModelWithCorners ℝ (F j) (H' j))
  [∀ j, ChartedSpace (H' j) (L j)] [∀ j, SigmaCompactSpace (L j)]
  [∀ j, IsManifold (I' j) ∞ (L j)]

/-- A smooth ambient two-chain with two labelled smooth sides evaluates to its integral. -/
theorem areaEvaluationFamily_of_twoSmoothSides
    (φ : SmoothForm I M ℝ 2) (hφ : mextDeriv φ.val = 0)
    (hSmooth : ∀ j, ContMDiff (I' j) I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : L j → M) φ.val = 0)
    (c : (Cₘ I M).X 2) (l : ∀ j, (Cₘ (I' j) (L j)).X 1) :
    areaEvaluationFamily L I' φ hφ hSmooth hVan
      (ofChains (X := TopCat.of M) L ((smoothChainInclusion (N := M) I).f 2 c)
        (side (X := TopCat.of M) L 0 1 ((smoothChainInclusion (N := L 0) (I' 0)).f 1 (l 0)) +
          side (X := TopCat.of M) L 1 1 ((smoothChainInclusion (N := L 1) (I' 1)).f 1 (l 1)))) =
      (integrationIntCochain φ.val).hom c := by
  classical
  let c' := (smoothChainInclusion (N := M) I).f 2 c
  let l₀ := side (X := TopCat.of M) L 0 1 ((smoothChainInclusion (N := L 0) (I' 0)).f 1 (l 0))
  let l₁ := side (X := TopCat.of M) L 1 1 ((smoothChainInclusion (N := L 1) (I' 1)).f 1 (l 1))
  let w := areaEvaluationFamily L I' φ hφ hSmooth hVan
  have hsplit : ofChains (X := TopCat.of M) L c' (l₀ + l₁) =
      (ofChains (X := TopCat.of M) L c' 0 + ofChains (X := TopCat.of M) L 0 l₀) +
        ofChains (X := TopCat.of M) L 0 l₁ := by
    rw [← ofChains_add, ← ofChains_add]
    simp
  change w (ofChains (X := TopCat.of M) L c' (l₀ + l₁)) = _
  rw [hsplit, map_add, map_add, show w (ofChains (X := TopCat.of M) L c' 0) = _ from areaEvaluationFamily_ambient L I' φ hφ hSmooth hVan c,
    show w (ofChains (X := TopCat.of M) L 0 l₀) = 0 from areaEvaluationFamily_side L I' φ hφ hSmooth hVan 0 (l 0),
    show w (ofChains (X := TopCat.of M) L 0 l₁) = 0 from areaEvaluationFamily_side L I' φ hφ hSmooth hVan 1 (l 1)]
  simp


/-- **Area of a smooth labelled square.** If a labelled square is the restriction of a map of the
plane that is smooth near the unit square, and its bottom and top edges are restrictions of
curves in the labels that are smooth near the unit interval, then the area evaluation of its
class is the integral of the area density over the unit square. -/
theorem areaEvaluationFamily_polygonClass_eq_setIntegral (σ : SmoothTwoForm I M)
    (hclosed : mextDeriv σ.val = 0)
    (hSmooth : ∀ j, ContMDiff (I' j) I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : L j → M) σ.val = 0)
    {xm xp : M} (w : LabelledSquare L xm xp)
    {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsq : unitSquare ⊆ U)
    (hW : ContMDiffOn P I ∞ W U) (hWw : ∀ p, w.toContinuousMap p = W (p.1, p.2))
    {γ₀ : ℝ → L 0} {V₀ : Set ℝ} (hV₀ : IsOpen V₀) (hsq₀ : Icc 0 1 ⊆ V₀)
    (hγ₀ : ContMDiffOn 𝓘(ℝ, ℝ) (I' 0) ∞ γ₀ V₀)
    (hγ₀w : ∀ s : unitInterval, (γ₀ s : M) = w.toContinuousMap (s, 0))
    {γ₁ : ℝ → L 1} {V₁ : Set ℝ} (hV₁ : IsOpen V₁) (hsq₁ : Icc 0 1 ⊆ V₁)
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) (I' 1) ∞ γ₁ V₁)
    (hγ₁w : ∀ s : unitInterval, (γ₁ s : M) = w.toContinuousMap (s, 1)) :
    areaEvaluationFamily L I' σ hclosed hSmooth hVan w.polygonClass =
      ∫ z in unitSquare, planeAreaDensity σ.val W z := by
  let e₀ := ((smoothSingularSubcomplex (I' 0) (L 0) : SSet).ιChainComplex (R := Zₘ)
    (intervalEdge hV₀ hsq₀ hγ₀)).hom 1
  let e₁ := ((smoothSingularSubcomplex (I' 1) (L 1) : SSet).ιChainComplex (R := Zₘ)
    (intervalEdge hV₁ hsq₁ hγ₁)).hom 1
  have hb := smoothChainInclusion_intervalEdge hV₀ hsq₀ hγ₀ w.bottomPath fun z ↦
    Subtype.ext (by rw [LabelledSquare.coe_bottomPath, ← hγ₀w, coe_simplexWeight])
  have ht := smoothChainInclusion_intervalEdge hV₁ hsq₁ hγ₁ w.topPath fun z ↦
    Subtype.ext (by rw [LabelledSquare.coe_topPath, ← hγ₁w, coe_simplexWeight])
  have hrep : w.polygonClass = PolygonClass.ofChains (X := TopCat.of M) L
      ((PolygonClass.smoothChainInclusion (N := M) I).f 2 (squareSmoothChain hU hsq hW))
      (PolygonClass.side (X := TopCat.of M) L 0 1
          ((PolygonClass.smoothChainInclusion (N := L 0) (I' 0)).f 1 e₀) +
        PolygonClass.side (X := TopCat.of M) L 1 1
          ((PolygonClass.smoothChainInclusion (N := L 1) (I' 1)).f 1 (-e₁))) := by
    rw [LabelledSquare.polygonClass_eq, smoothChainInclusion_squareSmoothChain hU hsq hW _ hWw,
      map_neg, map_neg, hb, ht, sub_eq_add_neg, sub_eq_add_neg]
  rw [hrep, ← integrationIntCochain_squareSmoothChain hU hsq hW σ]
  exact areaEvaluationFamily_of_twoSmoothSides L I' σ hclosed hSmooth hVan _
    (Fin.cases e₀ (Fin.cases (-e₁) fun i ↦ i.elim0))


end JainFirst.Unconditional.Extraction.EnergyArea

namespace JainFirst.Floer

open JainFirst.Unconditional.Extraction.EnergyArea

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F H' : Fin 2 → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] [∀ j, TopologicalSpace (H' j)]
  {I' : ∀ j, ModelWithCorners ℝ (F j) (H' j)}
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  [∀ j, ChartedSpace (H' j) (nativeTwoLabels L₀ L₁ j)]
  [∀ j, IsManifold (I' j) ∞ (nativeTwoLabels L₀ L₁ j)]
  [∀ j, SigmaCompactSpace (nativeTwoLabels L₀ L₁ j)]
  {input output : HamiltonianChord D L₀ L₁}

/-- Symplectic area on the actual native integral class, retaining both boundary
labels through the canonical bijective reindexing. -/
def nativeClassAreaFamily (hclosed : mextDeriv form.val = 0)
    (hSmooth : ∀ j, ContMDiff (I' j) I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : nativeTwoLabels L₀ L₁ j → M) form.val = 0) :
    PolygonClass (TopCat.of M) (stripLabels L₀ L₁) →ₗ[ℤ] ℝ :=
  (areaEvaluationFamily (nativeTwoLabels L₀ L₁) I' form hclosed hSmooth hVan).comp
    (nativeClassUnrelabel L₀ L₁).hom

/-- The native labelled polygon class has symplectic area equal to geometric
energy minus the Hamiltonian end correction. Neither a cap-class equality nor
an area-limit identity is a premise: both are constructed from the actual strip. -/
theorem Strip.areaEvaluationFamily_nativeClass_eq_energy_sub_hamiltonian
    (u : Strip D input output) (hω : form.IsNondegenerate)
    (hclosed : mextDeriv form.val = 0)
    (hL : ∀ j, IsSmoothEmbedding (I' j) I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : nativeTwoLabels L₀ L₁ j → M) form.val = 0)
    {σMinus σPlus : SymplecticForm V}
    (ψMinus ψPlus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {xMinus xPlus : M}
    (hxMinus : xMinus ∈ ψMinus.source) (hxPlus : xPlus ∈ ψPlus.source)
    (hcentreMinus : ψMinus xMinus = 0) (hcentrePlus : ψPlus xPlus = 0)
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus)
    {QMinus₀ QMinus₁ QPlus₀ QPlus₁ : Submodule ℝ V}
    (hMinus₀ : ψMinus.toOpenPartialHomeomorph.IsImage L₀ QMinus₀)
    (hMinus₁ : ψMinus.toOpenPartialHomeomorph.IsImage L₁ QMinus₁)
    (hPlus₀ : ψPlus.toOpenPartialHomeomorph.IsImage L₀ QPlus₀)
    (hPlus₁ : ψPlus.toOpenPartialHomeomorph.IsImage L₁ QPlus₁)
    (hformMinus : ∀ y ∈ ψMinus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σMinus (mfderiv I 𝓘(ℝ, V) ψMinus y v) (mfderiv I 𝓘(ℝ, V) ψMinus y w))
    (hformPlus : ∀ y ∈ ψPlus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σPlus (mfderiv I 𝓘(ℝ, V) ψPlus y v) (mfderiv I 𝓘(ℝ, V) ψPlus y w)) :
    areaEvaluationFamily (nativeTwoLabels L₀ L₁) I' form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass) =
        u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral) := by
  obtain ⟨a, b, W, ha, hb, _, _, hclass, hcap⟩ :=
    u.exists_capped_family_representatives hω hL ψMinus ψPlus hxMinus hxPlus
      hcentreMinus hcentrePlus hendMinus hendPlus hMinus₀ hMinus₁ hPlus₀ hPlus₁
      hformMinus hformPlus
  have harea (n : ℕ) :
      areaEvaluationFamily (nativeTwoLabels L₀ L₁) I' form hclosed
        (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass) =
          ∫ z in unitSquare, planeAreaDensity form.val (W n).map z := by
    rw [← hclass n]
    exact areaEvaluationFamily_polygonClass_eq_setIntegral (nativeTwoLabels L₀ L₁) I' form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (W n).toLabelledSquare
      (W n).isOpen_domain (W n).unitSquare_subset (W n).contMDiffOn_map (W n).apply_eq
      (W n).isOpen_bottomDomain (W n).Icc_subset_bottomDomain
      (W n).contMDiffOn_bottomCurve (W n).bottomCurve_eq
      (W n).isOpen_topDomain (W n).Icc_subset_topDomain
      (W n).contMDiffOn_topCurve (W n).topCurve_eq
  have hlim := hcap.add (u.tendsto_integral_symplecticArea_full_windows hω ha hb)
  simp only [zero_add] at hlim
  have hconstant : Tendsto (fun _ : ℕ ↦
      areaEvaluationFamily (nativeTwoLabels L₀ L₁) I' form hclosed
        (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass))
      atTop (𝓝 (u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral))) := by
    apply hlim.congr
    intro n
    rw [sub_add_cancel, harea n]
  exact tendsto_nhds_unique tendsto_const_nhds hconstant


end JainFirst.Floer
