module

public import JainFirst.NativeInterface.GraphPolygonBodyCover
public import JainFirst.NativeInterface.PolygonBodyFrameCoefficients
public import JainFirst.NativeInterface.PolygonBodyCompactPatches
public import JainFirst.NativeInterface.PolygonSmoothCore
import all JainFirst.NativeInterface.GraphPolygonBodyCover
import all JainFirst.NativeInterface.GraphPolygonBodyFrames

/-! The actual local parametrix on one graph polygon body window. Both
compositions act by the same physical partition weight. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer Floer.V4 V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "p₄" => ((4 : ℝ≥0) : ℝ≥0∞)
local notation "ModelOp[" c "]" =>
  stripConstantPrincipal (StripTransverseModel.principal c 0) 0 (StripTransverseModel.planes c) p₄

local instance : Fact ((1 : ℝ≥0∞) ≤ p₄) := ⟨by norm_num⟩

section Model

variable {Fibre : Type} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

private theorem constantBodyModel_ae (c : StripTransverseModel Fibre)
    (v : StripW1p 0 c.planes p₄) :
    (ModelOp[c] v : Point → Fibre) =ᵐ[μStrip] fun q ↦
      stripCRJetCoefficient (c.principal 0) 0 (v.val q) := by
  simpa only [stripCRJetCoefficient_apply,zero_apply,add_zero] using
    stripConstantPrincipal_ae (c.principal 0) 0 c.planes p₄ v

private theorem constantBodyModel_isInvertible (c : StripTransverseModel Fibre) :
    ModelOp[c].IsInvertible := by
  obtain ⟨ε,hε,hInv⟩ := c.exists_smallWeight_isInvertible
  simpa only [ENNReal.coe_ofNat] using hInv 0 (by simpa only [abs_zero] using hε)

omit [FiniteDimensional ℝ Fibre] in
private theorem indicator_bodyWeight_ae (S : SobolevData) {U W : Set ℂ}
    {β ρ : ℂ → ℝ} (hρU : tsupport ρ ⊆ U)
    (hW : ∀ z ∈ openDisc, z ∈ closure U → z ∈ W) (g : ℂ → Fibre) :
    W.indicator (fun z ↦ (β z * ρ z) • g z) =ᵐ[S.measure]
      fun z ↦ (β z * ρ z) • g z := by
  filter_upwards [ae_mem_polygonOpenDisc S] with z hz
  by_cases hzW : z ∈ W
  · exact indicator_of_mem hzW _
  · have hρ₀ : ρ z = 0 := by
      by_contra h
      exact hzW (hW z hz (subset_closure (hρU (subset_tsupport ρ h))))
    simp only [indicator_of_notMem hzW,hρ₀,mul_zero,zero_smul]

end Model

section Graph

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
local notation "ModelX[" c "]" => StripW1p 0 (StripTransverseModel.planes c) p₄
local notation "Ym" => Lp Fibre p₄ μStrip

/-- On each actual graph body frame, the same four original-space maps
have both compact defects and the physical body partition composition.
The local inverse is the actual zero-weight transverse strip inverse. -/
theorem GraphBodyFrameWindow.exists_compactParametrixMaps
    {C : ℂ → AlmostComplexStructure Fibre} {U K : Set ℂ}
    (hFrame : GraphBodyFrameWindow G φ labels A hSide C U)
    (hS : S.Valid d) (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {Jc Bc : ℂ → Fibre →L[ℝ] Fibre}
    (hJc : ContDiffOn ℝ ∞ Jc d.surface) (hBc : ContDiffOn ℝ ∞ Bc d.surface)
    (hCJ : EqOn (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) Jc d.surface)
    (D : (X) →L[ℝ] (Y))
    (hD : ∀ x : X, (D x : ℂ → Fibre) =ᵐ[S.measure] fun z ↦
      nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (Jc z) (Bc z) (x.val z))
    (hK : IsCompact K) (hKS : K ⊆ d.surface) {β ρ : ℂ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β d.surface)
    (hβK : ∀ z ∈ d.surface, β z ≠ 0 → z ∈ K)
    (hρ : ContDiff ℝ ∞ ρ) (hρU : tsupport ρ ⊆ U) :
    ∃ (c : StripTransverseModel Fibre) (e : ModelX[c] ≃L[ℝ] Ym)
      (RX : (X) →L[ℝ] ModelX[c]) (LX : ModelX[c] →L[ℝ] (X))
      (RY : (Y) →L[ℝ] Ym) (LY : Ym →L[ℝ] (Y)),
      e.toContinuousLinearMap = ModelOp[c] ∧
      IsCompactOperator (e.toContinuousLinearMap.comp RX - RY.comp D) ∧
      IsCompactOperator (D.comp LX - LY.comp e.toContinuousLinearMap) ∧
      (∀ x : X, (fun z ↦ ((LX (RX x)).val z).1) =ᵐ[S.measure]
        fun z ↦ (β z * ρ z) • (x.val z).1) ∧
      ∀ y : Y, (LY (RY y) : ℂ → Fibre) =ᵐ[S.measure] fun z ↦ (β z * ρ z) • y z := by
  let J : ℂ → Fibre →L[ℝ] Fibre := fun z ↦ (C z).toLinearMap.toContinuousLinearMap
  have hJ : ContDiffOn ℝ ∞ J d.surface := hJc.congr hCJ
  have hJ₂ (z : ℂ) (_ : z ∈ d.surface) : J z * J z = -1 :=
    (C z).toContinuousLinearMap_mul_self
  have hD' (x : X) : (D x : ℂ → Fibre) =ᵐ[S.measure] fun z ↦
      nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (J z) (Bc z) (x.val z) := by
    filter_upwards [hD x, ae_mem_polygonOpenDisc S] with z hz hi
    have hEq : J z = Jc z := hCJ (DiscBoundaryExpansion.openDisc_subset_surface d hi)
    rwa [hEq]
  have hLocal :
      ∃ (c : StripTransverseModel Fibre) (W : Set ℂ)
        (RX : (X) →L[ℝ] ModelX[c]) (LX : ModelX[c] →L[ℝ] (X))
        (RY : (Y) →L[ℝ] Ym) (LY : Ym →L[ℝ] (Y)),
        (∀ z ∈ openDisc, z ∈ closure U → z ∈ W) ∧
        IsCompactOperator (ModelOp[c].comp RX - RY.comp D) ∧
        IsCompactOperator (D.comp LX - LY.comp ModelOp[c]) ∧
        (∀ x : X, (fun z ↦ ((LX (RX x)).val z).1) =ᵐ[S.measure]
          W.indicator (fun z ↦ (β z * ρ z) • (x.val z).1)) ∧
        ∀ y : Y, (LY (RY y) : ℂ → Fibre) =ᵐ[S.measure]
          W.indicator (fun z ↦ (β z * ρ z) • y z) := by
    rcases hFrame with ⟨P,F,hF,hUP,hInv⟩ | ⟨i,P,F,hF,hUP,hInv⟩
    · obtain ⟨a,b,η,ha,haS,haJ,hb,hbS,hbJ,hη,hηS,hηOne,hProd,_,_,_⟩ :=
        P.exists_compactFrameCoefficients d _ J F hF hK hInv hβ hβK hρ hρU
      have hM₂ : F.model.principal 0 * F.model.principal 0 = -1 :=
        F.model.complexStructure.toContinuousLinearMap_mul_self
      obtain ⟨RX,LX,RY,LY,hRead,hWrite,hX,hY⟩ :=
        InteriorPatch.exists_compactParametrixMaps (p := (4 : ℝ≥0))
          (Trace) F.model.planes (F.model.principal 0) 0 D ModelOp[F.model] P
          (by norm_num) hS hτ hσ hJ hJ₂ hBc hM₂ hD' (constantBodyModel_ae F.model)
          a ha haS haJ b hb hbS hbJ η hη hηS
          (fun q _ hq ↦ (hηOne q hq).self_of_nhds) (fun z ↦ β z * ρ z) hProd
      exact ⟨F.model,P.physical,RX,LX,RY,LY,fun _ _ h ↦ hUP h,hRead,hWrite,hX,hY⟩
    · obtain ⟨a,b,η,ha,haS,haJ,haL,hb,hbS,hbJ,hbL,hη,hηS,hηOne,hProd,_,_,_⟩ :=
        P.exists_compactFrameCoefficients _ J F hF hK hKS hUP hInv hβ hβK hρ hρU
      have haTrace (s : ℝ) (hs : (s,0) ∈ P.modelWindow) :
          MapsTo (a (s,0)) (Trace i (P.chart (s,0))) (F.model.planes false s) := by
        simpa only [BoundaryPatch.graphPlanes, ite_false, Bool.false_eq_true] using haL s hs
      have hbTrace (s : ℝ) (hs : (s,0) ∈ P.modelWindow) :
          MapsTo (b (s,0)) (F.model.planes false s) (Trace i (P.chart (s,0))) := by
        simpa only [BoundaryPatch.graphPlanes, ite_false, Bool.false_eq_true] using hbL s hs
      have hM₂ : F.model.principal 0 * F.model.principal 0 = -1 :=
        F.model.complexStructure.toContinuousLinearMap_mul_self
      obtain ⟨RX,LX,RY,LY,hRead,hWrite,hX,hY⟩ :=
        BoundaryPatch.exists_compactParametrixMaps (p := (4 : ℝ≥0))
          (Trace) F.model.planes (F.model.principal 0) 0 D ModelOp[F.model] P
          (by norm_num) hS hτ hσ hJ hJ₂ hBc hM₂ hD' (constantBodyModel_ae F.model)
          a ha haS haJ haTrace b hb hbS hbJ hbTrace η hη hηS
          (fun q _ hq ↦ (hηOne q hq).self_of_nhds) (fun z ↦ β z * ρ z)
          (fun z hz ↦ hProd z ⟨hz.1,DiscBoundaryExpansion.openDisc_subset_surface d hz.2⟩)
      exact ⟨F.model,P.physicalInterior,RX,LX,RY,LY,fun _ hz h ↦ ⟨hUP h,hz⟩,hRead,hWrite,hX,hY⟩
  obtain ⟨c,W,RX,LX,RY,LY,hW,hRead,hWrite,hX,hY⟩ := hLocal
  obtain ⟨e,he⟩ := constantBodyModel_isInvertible c
  refine ⟨c,e,RX,LX,RY,LY,he,?_,?_,?_,?_⟩
  · rw [he]
    exact hRead
  · rw [he]
    exact hWrite
  · intro x
    exact (hX x).trans (indicator_bodyWeight_ae S hρU hW (fun z ↦ (x.val z).1))
  · intro y
    exact (hY y).trans (indicator_bodyWeight_ae S hρU hW y)

end Graph

end JainFirst.NativeInterface.PolygonBodyLocalization
