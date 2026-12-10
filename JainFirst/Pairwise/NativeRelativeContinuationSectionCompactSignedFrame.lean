module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmNormalizedEndAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedTailActualDefect
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile

/-!
# Signed end frames for the same compact linearization

The actual limiting G/F symbols, original trace projections, retained
weight and decay rate produce one signed end frame with both covariant
defect estimates. Model invertibility is proved internally from the
normalized original end attachment and its retained spectral gap.

The theorem has no invertibility premise and chooses no second section
or state operator. It is an adapter to the existing signed-frame engine;
global Fredholm composition and original geometric assembly remain
separate. This source is uncompiled research.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData NativeSelectedContinuationSection
  NativeSelectedContinuationFredholm
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" positive => ite (positive = true) (atTop : Filter ℝ) atBot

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
local notation "Jet" => CompactReadoutJet (Dart Edge)

local notation "Endo" => Fibre →L[ℝ] Fibre

namespace RetainedCompactSectionConstruction

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The normalized original end proves signed-model invertibility at the
same delta. The existing frame constructor then gives both full
covariant defects for this packet's actual state coefficients. -/
theorem exists_actualSignedEndFrame_of_normalizedEnd
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (hδ : 0 ≤ δ) (positive : Bool) {r : ℝ} (hr : 0 < r)
    (β : ℝ → Jet) (hβ : ContDiffOn ℝ ∞ β Width)
    {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖P.reference.background (s, t) - β t‖ ≤ B * Real.exp (-r * |s|))
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hP : ∀ b s, (Proj b s).range = P.reference.planes b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ b v, ProjEnd b (ProjEnd b v) = ProjEnd b v)
    (hRate : ∀ b, ∃ A > (0 : ℝ), ∀ᶠ s in tail positive,
      ‖Proj b s - ProjEnd b‖ + ‖deriv (Proj b) s‖ ≤ A * Real.exp (-r * |s|))
    (hEnd : NormalizedEndAttachment δ (ProjEnd false).range (ProjEnd true).range
      (fun t ↦ P.principal (p₀, β t, 0))
      (fun t ↦ fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, β t, x)) 0)) :
    ∃ F : SignedContinuationTimeEndFrame positive (if positive then δ else -δ) r
        P.reference.planes P.statePrincipal,
      ∃ B' ≥ (0 : ℝ), ∀ z ∈
          ({z | F.depth < signedStripTailLength (!positive) z} ∩ openStrip),
        ‖stripFibreCRCorrection F.intoModel F.principal P.statePotential F.potential z‖ ≤
          B' * Real.exp (-r * |z.1|) ∧
        ‖stripFibreCRCorrection F.outOfModel P.statePrincipal F.potential P.statePotential z‖ ≤
          B' * Real.exp (-r * |z.1|) := by
  let Q (b : Bool) (_ : ℝ) := (ProjEnd b).range
  have hQ (b : Bool) (s : ℝ) : (ProjEnd b).range = Q b s := rfl
  let J₀ (t : ℝ) := P.principal (p₀,β t,0)
  let Z₀ (t : ℝ) := fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀,β t,x)) 0
  let μ (s : ℝ) := Real.exp (-r * |s|)
  have hμ : Tendsto μ (tail positive) (𝓝 0) := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  obtain ⟨hJ₀,hZ₀,⟨A,hA,hCoeff⟩,M₀,Jb,Zb,hJb,hZb,hB₀,hM⟩ :=
    P.exactTimeReference positive β hβ hμ hB hTail
  have hInv :
      (stripJetOperator 0 Q 4
        (stripDirectionalSymbol M₀ (if positive then δ else -δ))).IsInvertible := by
    have hQ' :
        (fun b (_ : ℝ) ↦ if b = true then (ProjEnd true).range else (ProjEnd false).range) = Q := by
      funext b s
      cases b <;> rfl
    rw [← hQ']
    exact hEnd.signedInvertible hδ positive hJ₀ M₀ hM
  obtain ⟨Jmax,Zmax,hJm,hZm,hBounds⟩ := P.exists_stateCoefficient_bound
  have hWidth : MapsTo (Prod.snd : Point → ℝ) openStrip Width := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hPos : ContinuousOn P.statePrincipal openStrip :=
    P.statePrincipal_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hJ : ContinuousOn (J₀ ∘ Prod.snd) openStrip :=
    hJ₀.continuousOn.comp continuous_snd.continuousOn hWidth
  have hZ : ContinuousOn (Z₀ ∘ Prod.snd) openStrip :=
    hZ₀.continuousOn.comp continuous_snd.continuousOn hWidth
  have hCoeffJ (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖P.statePrincipal (s,t) - J₀ t‖ ≤ ε := by
    have H := hμ.const_mul A
    rw [mul_zero] at H
    filter_upwards [hCoeff,H.eventually (Iic_mem_nhds hε)] with s hS he t ht
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hS t (Ioo_subset_Icc_self ht))).trans he
  have hZRate : ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1, ‖P.statePotential (s,t) - Z₀ t‖ ≤ A * μ s := by
    filter_upwards [hCoeff] with s hS t ht
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hS t (Ioo_subset_Icc_self ht))
  obtain ⟨depth,hDepth⟩ := exists_cobordismFixedBoundary_depth_of_eventually positive _ hZRate
  obtain ⟨F,_,hFZ,hFdepth⟩ := exists_signedContinuationTimeEndFrame positive (if positive then δ else -δ)
    depth hr P.reference.planes Q P.statePrincipal (J₀ ∘ Prod.snd) (Z₀ ∘ Prod.snd) Proj ProjEnd hP hQ hPi hQi hProj hRate
    hPos hJ hZ ⟨Jmax,hJm,fun z _ ↦ (hBounds z).1⟩ ⟨Jb,hJb,fun z hz ↦ (hB₀ z.2 (hWidth hz)).1⟩
    hCoeffJ M₀ hM hInv
  refine ⟨F,F.covariantDefect_of_actualPotential P.statePotential
    ⟨Jmax,hJm,fun z _ ↦ (hBounds z).1⟩ ⟨Zmax,hZm,fun z _ ↦ (hBounds z).2⟩
    ⟨Zb,hZb,fun z hz ↦ ?_⟩ hA (fun z hz ↦ ?_)⟩
  · rw [hFZ]
    exact (hB₀ z.2 (hWidth hz)).2
  · rw [hFZ]
    exact hDepth z (hFdepth.trans_lt hz.1) z.2 hz.2


end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
