module

public import JainFirst.NativeInterface.GraphPolygonBodyParametrix
public import JainFirst.NativeInterface.GraphPolygonBodyEndPartition
public import JainFirst.NativeInterface.PolygonLocalFredholm
public import JainFirst.NativeInterface.PolygonSmoothCore

/-! The whole compact graph-polygon body is constructed here from its
actual compatible coefficient. Only the original end models are supplied. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer Floer.V4 V2 V2.MarkedAffineSplice JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "p₄" => ((4 : ℝ≥0) : ℝ≥0∞)
local instance : Fact ((1 : ℝ≥0∞) ≤ p₄) := ⟨by norm_num⟩

private def joinedModel {ι κ : Type} (X : ι → Type) (Y : κ → Type) : ι ⊕ κ → Type
  | .inl i => X i
  | .inr j => Y j

private instance joinedModelNormedAddCommGroup {ι κ : Type} (X : ι → Type) (Y : κ → Type)
    [∀ i, NormedAddCommGroup (X i)] [∀ j, NormedAddCommGroup (Y j)] :
    (i : ι ⊕ κ) → NormedAddCommGroup (joinedModel X Y i)
  | .inl i => inferInstanceAs (NormedAddCommGroup (X i))
  | .inr j => inferInstanceAs (NormedAddCommGroup (Y j))

private instance joinedModelNormedSpace {ι κ : Type} (X : ι → Type) (Y : κ → Type)
    [∀ i, NormedAddCommGroup (X i)] [∀ j, NormedAddCommGroup (Y j)]
    [∀ i, NormedSpace ℝ (X i)] [∀ j, NormedSpace ℝ (Y j)] :
    (i : ι ⊕ κ) → NormedSpace ℝ (joinedModel X Y i)
  | .inl i => inferInstanceAs (NormedSpace ℝ (X i))
  | .inr j => inferInstanceAs (NormedSpace ℝ (Y j))

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : Domain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n+1) → Option Floer.V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (Floer.V2.decoratedLabels G (labels i)))
  {S : SobolevData} {τ σ : ℂ → ℂ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Trace" => A.planes G φ labels hSide
local notation "X" => PolygonW1p S d (Trace) p₄
local notation "Y" => PolygonLp (V := Fibre) S p₄
local notation "Ym" => Lp Fibre p₄ (volume.restrict Floer.openStrip)

/-- All body maps and their exact partition are constructed from the original
compatible graph coefficient. The remaining local hypotheses concern only the
specified ends, on the same original source, target, measure and operator. -/
theorem graphPolygon_isFredholm_of_endModels
    (hn : 1 ≤ n) (R : AffineEndRadii d hn) {cutoff : ℝ} (hcutoff : 0 ≤ cutoff)
    (T : PolygonValueTube (I := sphereProductModel (Dart E))
      (M := Dart E → UnitSphere) d S (Trace) p₄)
    (hS : S.Valid d) (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (C : ℂ → AlmostComplexStructure Fibre)
    (hComp : ∀ z ∈ d.surface,
      (GraphPolygonReferenceField.modelSymplecticForm u).Compatible (C z))
    {Jc Bc : ℂ → Fibre →L[ℝ] Fibre}
    (hJc : ContDiffOn ℝ ∞ Jc d.surface) (hBc : ContDiffOn ℝ ∞ Bc d.surface)
    (hCJ : EqOn (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) Jc d.surface)
    (D : (X) →L[ℝ] (Y))
    (hD : ∀ x : X, (D x : ℂ → Fibre) =ᵐ[S.measure] fun z ↦
      nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (Jc z) (Bc z) (x.val z))
    {Xe Ye : Fin (n+1) → Type}
    [∀ i, NormedAddCommGroup (Xe i)] [∀ i, NormedSpace ℝ (Xe i)]
    [∀ i, NormedAddCommGroup (Ye i)] [∀ i, NormedSpace ℝ (Ye i)]
    (eEnd : ∀ i, Xe i ≃L[ℝ] Ye i)
    (readEndX : ∀ i, (X) →L[ℝ] Xe i) (writeEndX : ∀ i, Xe i →L[ℝ] (X))
    (readEndY : ∀ i, (Y) →L[ℝ] Ye i) (writeEndY : ∀ i, Ye i →L[ℝ] (Y))
    (hEndIn : ∀ i, IsCompactOperator
      ((eEnd i).toContinuousLinearMap.comp (readEndX i) - (readEndY i).comp D))
    (hEndOut : ∀ i, IsCompactOperator
      (D.comp (writeEndX i) - (writeEndY i).comp (eEnd i).toContinuousLinearMap))
    (hEndX : ∀ i (v : X),
      (fun z ↦ ((writeEndX i (readEndX i v)).val z).1) =ᵐ[S.measure]
        fun z ↦ R.endCutoff cutoff i z • (v.val z).1)
    (hEndY : ∀ i (v : Y), (writeEndY i (readEndY i v) : ℂ → Fibre) =ᵐ[S.measure]
      fun z ↦ R.endCutoff cutoff i z • v z) : D.IsFredholm := by
  classical
  have hC : ContDiffOn ℝ ∞ (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) d.surface :=
    hJc.congr hCJ
  obtain ⟨K,F,U,ρ,η,hK,hKS,hSupport,hFrames,hρ,_,_,_,hPartition⟩ :=
    exists_finite_graphBodyEndPartition G φ labels A hSide hn R hcutoff C hC hComp
  have hβ : ContDiffOn ℝ ∞ (R.bodyCutoff cutoff) d.surface :=
    fun z hz ↦ (R.bodyCutoff_contDiffAt cutoff hz).contDiffWithinAt
  choose c e RX LX RY LY he hIn hOut hX hY using fun j : F ↦
    (hFrames j).2.2.exists_compactParametrixMaps G φ labels A hSide
      hS hτ hσ hJc hBc hCJ D hD hK hKS hβ hSupport (hρ j).1 (hρ j).2.2
  let Ix := Fin (n+1) ⊕ F
  let Xlocal : Ix → Type := joinedModel Xe (fun j ↦ StripW1p 0 (c j).planes p₄)
  let Ylocal : Ix → Type := joinedModel Ye (fun _ : F ↦ Ym)
  let _ : (i : Ix) → NormedAddCommGroup (Xlocal i) :=
    joinedModelNormedAddCommGroup Xe (fun j ↦ StripW1p 0 (c j).planes p₄)
  let _ : (i : Ix) → NormedSpace ℝ (Xlocal i) :=
    joinedModelNormedSpace Xe (fun j ↦ StripW1p 0 (c j).planes p₄)
  let _ : (i : Ix) → NormedAddCommGroup (Ylocal i) :=
    joinedModelNormedAddCommGroup Ye (fun _ : F ↦ Ym)
  let _ : (i : Ix) → NormedSpace ℝ (Ylocal i) :=
    joinedModelNormedSpace Ye (fun _ : F ↦ Ym)
  let eAll : ∀ i, Xlocal i ≃L[ℝ] Ylocal i := fun i ↦
    match i with | .inl i => eEnd i | .inr j => e j
  let rX : ∀ i, (X) →L[ℝ] Xlocal i := fun i ↦
    match i with | .inl i => readEndX i | .inr j => RX j
  let lX : ∀ i, Xlocal i →L[ℝ] (X) := fun i ↦
    match i with | .inl i => writeEndX i | .inr j => LX j
  let rY : ∀ i, (Y) →L[ℝ] Ylocal i := fun i ↦
    match i with | .inl i => readEndY i | .inr j => RY j
  let lY : ∀ i, Ylocal i →L[ℝ] (Y) := fun i ↦
    match i with | .inl i => writeEndY i | .inr j => LY j
  let weights : Ix → ℂ → ℝ :=
    Sum.elim (R.endCutoff cutoff) (fun j z ↦ R.bodyCutoff cutoff z * ρ j z)
  apply polygon_isFredholm_of_localModels T hS D eAll rX lX rY lY weights
  · intro i v
    cases i with
    | inl i => exact hEndX i v
    | inr j => exact hX j v
  · intro i v
    cases i with
    | inl i => exact hEndY i v
    | inr j => exact hY j v
  · filter_upwards [ae_mem_polygonOpenDisc S] with z hz
    change (∑ i : Fin (n+1) ⊕ F,
      Sum.elim (R.endCutoff cutoff) (fun j w ↦ R.bodyCutoff cutoff w * ρ j w) i z) = 1
    rw [Fintype.sum_sum_type]
    exact hPartition z (DiscBoundaryExpansion.openDisc_subset_surface d hz)
  · intro i
    cases i with
    | inl i => exact hEndIn i
    | inr j => exact hIn j
  · intro i
    cases i with
    | inl i => exact hEndOut i
    | inr j => exact hOut j

end JainFirst.NativeInterface.PolygonBodyLocalization
