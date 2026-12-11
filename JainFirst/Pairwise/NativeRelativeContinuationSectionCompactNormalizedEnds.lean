module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenFeatureJetSmooth
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmEndSymbolTransfer
import all JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile

/-!
# Transfer the physical frozen end to the literal compact packet

The original cap and ContinuationData stay fixed at the retained p₀.
Exponential convergence of the actual background places its complete
closed-width limit in the packet's own coefficient domain. Equality of
the physical nonlinear readout germ then transfers the normalized end
model to the literal principal and zeroth derivative of this same P.

The physical normalized model is an intermediate geometric input; the
arbitrary-cap construction and original end certificates supply it.
This source does not assert Fredholmness and does not replace P by a
cap-one admissible-family section. It is uncompiled research.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData NativeSelectedContinuationSection
  NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop

-- Bind the canonical product and continuous-linear-map structures of the
-- existing finite first jet. No additional structure or analytic input is assumed.
private local instance compactNormalizedJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (CompactReadoutJet index) := by
  let _ : NormedSpace ℝ (CompactReadoutFeature index) := by
    unfold CompactReadoutFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (CompactReadoutFeature index) :=
    smulCommClass_self ℝ (CompactReadoutFeature index)
  let _ : Module ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

private local instance compactNormalizedJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Ambient" => Dart Edge → Vec3
local notation "Jet" => CompactReadoutJet (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)

namespace RetainedCompactSectionConstruction

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- A physical frozen model transfers to this packet's exact coefficients.
No domain, vertical-injectivity or coefficient-equality assumption is
added at the limit: those follow from the retained packet and its actual
background convergence. The direction out = true is the negative end. -/
theorem normalizedEndAttachment_of_physicalReadout
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (out : Bool) {r : ℝ} (hr : 0 < r)
    (χInf : ℝ → CompactReadoutFeature (Dart Edge))
    (hχInf : ContDiffOn ℝ ∞ (fun z : Point ↦ χInf z.2) Floer.closedStrip)
    (hTail : ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖P.reference.background (s, t) - closedFrozenFeatureJet χInf t‖ ≤
        B * Real.exp (-r * |s|))
    (P₀ P₁ : Submodule ℝ Fibre)
    (F :
      let C := P.reference
      let data := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
      let J := continuationSpatialAmbientStructure incl C.normalize data.complexStructure
      let V (v : (HilbertParameters × Point) × Ambient) :=
        continuationSpatialAmbientHamiltonian (form := sphereProductForm (Dart Edge))
          incl C.normalize data.hamiltonian (v.1.2, v.2)
      NormalizedEndAttachment δ P₀ P₁
        (fun t ↦ NativeSelectedContinuationSection.principal C.readout C.clock J
          (p₀.2, frozenFeatureJet χInf t, (0 : Fibre)))
        (fun t ↦ fderiv ℝ (fun x : Fibre ↦
          NativeSelectedContinuationSection.zeroth C.readout C.clock J V
            (p₀.2, frozenFeatureJet χInf t, x)) 0)) :
    let β := closedFrozenFeatureJet χInf
    ContDiffOn ℝ ∞ β Width ∧
      Nonempty (NormalizedEndAttachment δ P₀ P₁
        (fun t ↦ P.principal (p₀, β t, 0))
        (fun t ↦ fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, β t, x)) 0)) := by
  let C := P.reference
  let data := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
  let J := continuationSpatialAmbientStructure incl C.normalize data.complexStructure
  let V (v : (HilbertParameters × Point) × Ambient) :=
    continuationSpatialAmbientHamiltonian (form := sphereProductForm (Dart Edge))
      incl C.normalize data.hamiltonian (v.1.2, v.2)
  let β := closedFrozenFeatureJet χInf
  have hβ : ContDiffOn ℝ ∞ β Width :=
    closedFrozenFeatureJet_contDiffOn χInf hχInf
  obtain ⟨B, _, hT⟩ := hTail
  have hR : Tendsto (fun s ↦ Real.exp (-r * |s|)) (tail out) (𝓝 0) := by
    cases out
    · exact cobordismFixedBoundary_exponentialMatrixRate_tendsto hr true
    · exact cobordismFixedBoundary_exponentialMatrixRate_tendsto hr false
  let _ : (tail out).NeBot := by
    cases out
    · change (atTop : Filter ℝ).NeBot
      infer_instance
    · change (atBot : Filter ℝ).NeBot
      infer_instance
  have hLimit (t : ℝ) (ht : t ∈ Width) :
      Tendsto (fun s : ℝ ↦ C.background (s, t)) (tail out) (𝓝 (β t)) := by
    refine (tendsto_iff_norm_sub_tendsto_zero
      (E := Jet) (f := fun s : ℝ ↦ C.background (s, t))
      (a := tail out) (b := β t)).2 ?_
    have hBr := hR.const_mul B
    rw [mul_zero] at hBr
    exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _))
      (hT.mono fun _ h ↦ h t ht) hBr
  have hDomain (t : ℝ) (ht : t ∈ Width) : β t ∈ C.backgroundDomain :=
    C.background_mem (isClosed_closure.mem_of_tendsto (hLimit t ht)
      (Eventually.of_forall fun s ↦ subset_closure (mem_range_self (s, t))))
  have hJc : ContinuousOn (fun t ↦ P.principal (p₀, β t, 0)) Width :=
    (P.principal_smooth.comp
      (contDiffOn_const.prodMk (hβ.prodMk contDiffOn_const))
      (fun t ht ↦ ⟨mem_univ _, hDomain t ht, mem_ball_self C.tube.radius_pos⟩)).continuousOn
  have hHalf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      P.principal (p₀, β t, 0) =
          NativeSelectedContinuationSection.principal C.readout C.clock J
            (p₀.2, β t, (0 : Fibre)) ∧
        fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, β t, x)) 0 =
          fderiv ℝ (fun x : Fibre ↦
            NativeSelectedContinuationSection.zeroth C.readout C.clock J V
              (p₀.2, β t, x)) 0 :=
    P.limit_eq_physicalReadout ht (β t) (hLimit t (Ioo_subset_Icc_self ht))
  have hSmoothInf : ContDiffOn ℝ ∞ χInf Width :=
    hχInf.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun t ht ↦ (show (0, t) ∈ Floer.closedStrip from ht))
  have hI (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : β t = frozenFeatureJet χInf t :=
    closedFrozenFeatureJet_eq_interior χInf ht
      (((hSmoothInf.differentiableOn (by simp)) t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2))
  refine ⟨hβ, ⟨F.transferSymbols hJc ?_ ?_⟩⟩
  · intro t ht
    exact (hHalf t ht).1.trans
      (congrArg (fun b ↦ NativeSelectedContinuationSection.principal C.readout C.clock J
        (p₀.2, b, (0 : Fibre))) (hI t ht))
  · intro t ht
    exact (hHalf t ht).2.trans
      (congrArg (fun b ↦ fderiv ℝ (fun x : Fibre ↦
        NativeSelectedContinuationSection.zeroth C.readout C.clock J V
          (p₀.2, b, x)) 0) (hI t ht))

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
