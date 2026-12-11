module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-!
# The literal compact packet's coefficients at a finite-background limit

The fixed parameter is the original p₀ and its ContinuationData is kept.
The actual arbitrary-cap native readout identifies the full nonlinear
G/F pair near displacement zero. Continuity in the retained finite
background then gives equality of germs, hence the exact zeroth fibre
derivative. No derivative of a merely pointwise limit is taken.

The original full parameter space, tube, background, radius and weight
are unchanged. No AdmissibleContinuationFamily, cap-one chart equality,
Fredholmness or regularity hypothesis is inserted. This research source
is uncompiled and outside the accepted implementation manifest.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

-- Bind the canonical product and continuous-linear-map structures of the
-- existing finite first jet. No additional structure or analytic input is assumed.
private local instance compactLimitJetNormedSpace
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

private local instance compactLimitJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

/-- Isolate the ordinary uniqueness-of-limits argument from the dependent
retained packet. Both maps and both source neighborhoods are explicit. -/
private theorem compactLimit_eq_of_continuousOn
    {T X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {l : Filter T} [l.NeBot] {f : T → X} {a : X}
    {U V : Set X} {G H : X → Y}
    (hG : ContinuousOn G U) (hH : ContinuousOn H V)
    (haU : a ∈ U) (haV : a ∈ V)
    (hf : Tendsto f l (𝓝 a))
    (hfU : ∀ᶠ i in l, f i ∈ U) (hfV : ∀ᶠ i in l, f i ∈ V)
    (hEq : (fun i ↦ G (f i)) =ᶠ[l] (fun i ↦ H (f i))) :
    G a = H a := by
  have hfWithinU : Tendsto f l (𝓝[U] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf, hfU⟩
  have hfWithinV : Tendsto f l (𝓝[V] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf, hfV⟩
  have hGU : Tendsto G (𝓝[U] a) (𝓝 (G a)) := hG a haU
  have hHV : Tendsto H (𝓝[V] a) (𝓝 (H a)) := hH a haV
  have hLeft : Tendsto (fun i ↦ G (f i)) l (𝓝 (G a)) :=
    Filter.Tendsto.comp hGU hfWithinU
  have hRight : Tendsto (fun i ↦ H (f i)) l (𝓝 (H a)) :=
    Filter.Tendsto.comp hHV hfWithinV
  exact tendsto_nhds_unique hLeft (hRight.congr' hEq.symm)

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
/-- At a limit of the actual retained background, the exact packet
principal and zeroth fibre derivative equal its physical finite readout.
The readout domain at the limit follows from the packet's own retained
open coefficient domain; it is not a new premise. -/
theorem limit_eq_physicalReadout
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    {l : Filter ℝ} [l.NeBot] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (β : Jet)
    (hβ : Tendsto (fun s ↦ P.reference.background (s, t)) l (𝓝 β)) :
    let C := P.reference
    let data := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
    let J := continuationSpatialAmbientStructure incl C.normalize data.complexStructure
    let V (v : (HilbertParameters × Point) × Ambient) :=
      continuationSpatialAmbientHamiltonian (form := sphereProductForm (Dart Edge))
        incl C.normalize data.hamiltonian (v.1.2, v.2)
    P.principal (p₀, β, 0) =
      NativeSelectedContinuationSection.principal C.readout C.clock J (p₀.2, β, 0) ∧
      fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, β, x)) 0 =
        fderiv ℝ (fun x : Fibre ↦
          NativeSelectedContinuationSection.zeroth C.readout C.clock J V (p₀.2, β, x)) 0 := by
  let C := P.reference
  let data := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
  let J := continuationSpatialAmbientStructure incl C.normalize data.complexStructure
  let V (v : (HilbertParameters × Point) × Ambient) :=
    continuationSpatialAmbientHamiltonian (form := sphereProductForm (Dart Edge))
      incl C.normalize data.hamiltonian (v.1.2, v.2)
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ C.ambientDomain) :=
    contDiffOn_continuationSpatialAmbientStructure incl C.normalize data.complexStructure
      C.ambientDomain_open (incl).contMDiff C.normalize_smooth
  have hV : ContDiffOn ℝ ∞ V (univ ×ˢ C.ambientDomain) := by
    have h := contDiffOn_continuationSpatialAmbientHamiltonian incl C.normalize
      (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate
      (incl).contMDiff C.normalize_smooth data.hamiltonian
    exact h.comp (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn
      (fun v hv ↦ ⟨mem_univ _, hv.2⟩)
  obtain ⟨hReadG, hReadF⟩ := contDiffOn_coefficients C.readout C.clock
    C.readout_smooth C.clock_smooth hJ hV
  have hCl : β ∈ closure (range C.background) :=
    isClosed_closure.mem_of_tendsto hβ
      (Eventually.of_forall fun s ↦ subset_closure (mem_range_self (s, t)))
  have hD := C.background_mem hCl
  have hOK : (β, (0 : Fibre)) ∈ domain C.readout C.ambientDomain :=
    C.coefficientDomain ⟨hD, mem_ball_self C.tube.radius_pos⟩
  let G (x : Jet × Fibre) : (Fibre →L[ℝ] Fibre) × Fibre :=
    (P.principal (p₀, x), P.zeroth (p₀, x))
  let H (x : Jet × Fibre) : (Fibre →L[ℝ] Fibre) × Fibre :=
    (NativeSelectedContinuationSection.principal C.readout C.clock J (p₀.2, x),
      NativeSelectedContinuationSection.zeroth C.readout C.clock J V (p₀.2, x))
  have hG : ContinuousOn G
      (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius) :=
    ((contDiffOn_coeff_freeze p₀ P.principal_smooth).prodMk
      (contDiffOn_coeff_freeze p₀ P.zeroth_smooth)).continuousOn
  have hH : ContinuousOn H (domain C.readout C.ambientDomain) :=
    ((contDiffOn_coeff_freeze p₀.2 hReadG).prodMk
      (contDiffOn_coeff_freeze p₀.2 hReadF)).continuousOn
  have hov := isOpen_domain C.readout C.readout_smooth C.ambientDomain_open
  have hBall : ∀ᶠ x : Fibre in 𝓝 (0 : Fibre), x ∈ ball (0 : Fibre) C.tube.radius :=
    isOpen_ball.mem_nhds (mem_ball_self C.tube.radius_pos)
  have hIn : Tendsto (fun x : Fibre ↦ (β, x)) (𝓝 0) (𝓝 (β, (0 : Fibre))) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hne : ∀ᶠ x : Fibre in 𝓝 (0 : Fibre),
      x ∈ ball (0 : Fibre) C.tube.radius ∧ (β, x) ∈ domain C.readout C.ambientDomain :=
    hBall.and (hIn.eventually (hov.mem_nhds hOK))
  have hp₀ : p₀ ∈ compactNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀)
  have hTail : data.ExactOnStripData A (sourceTails (|p₀.1| + 2)) :=
    compact_exact_local_tails Qf Qr bf br p₀.1 hp₀ p₀.2
  have hCap (z : Point) (y : Dart Edge → UnitSphere) :
      data.hamiltonian ((continuationBoundedLength (|p₀.1| + 2) z.1, z.2), y) =
          data.hamiltonian (z, y) ∧
        data.complexStructure.tangentEndomorphism
          ((continuationBoundedLength (|p₀.1| + 2) z.1, z.2), y) =
          data.complexStructure.tangentEndomorphism (z, y) :=
    data.coefficients_at_boundedLength
      (P := A) (Q := A) (R := |p₀.1| + 2) (by positivity)
      ⟨fun s hs ↦ hTail.hamiltonian s (Or.inl hs),
        fun s hs ↦ hTail.complexStructure s (Or.inl hs)⟩
      ⟨fun s hs ↦ hTail.hamiltonian s (Or.inr hs),
        fun s hs ↦ hTail.complexStructure s (Or.inr hs)⟩ z y
  have hPair : ∀ᶠ x : Fibre in 𝓝 (0 : Fibre), G (β, x) = H (β, x) := by
    filter_upwards [hne] with x hx
    have hβx : Tendsto (fun s ↦ (C.background (s, t), x)) l (𝓝 (β, x)) :=
      hβ.prodMk_nhds tendsto_const_nhds
    have hInDomain : ∀ᶠ s in l,
        (C.background (s, t), x) ∈ C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius :=
      Eventually.of_forall fun s ↦
        ⟨C.background_mem (subset_closure (mem_range_self (s, t))), hx.1⟩
    have hEventually : ∀ᶠ s in l,
        (C.background (s, t), x) ∈ domain C.readout C.ambientDomain :=
      hβx.eventually (hov.mem_nhds hx.2)
    have hEq : (fun s ↦ G (C.background (s, t), x)) =ᶠ[l]
        (fun s ↦ H (C.background (s, t), x)) := by
      filter_upwards [hEventually] with s hd
      have hz : (s, t) ∈ Floer.openStrip := ht
      have hzC : (s, t) ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
      have hI : Injective (vertical C.readout (C.feature (s, t), x)) := by
        have h := hd.1
        rw [C.background_jet (s, t) hzC] at h
        exact h
      obtain ⟨hg, hf⟩ := Coefficients.parameterCoefficients_match_native
        C.readout C.clock C.tube incl C.normalize C.ambientDomain_open (incl).contMDiff
        C.normalize_smooth C.inclusion_mem C.normalize_leftInverse
        (fun _ : HilbertParameters ↦ data) C.feature C.feature_smooth C.readout_smooth
        (|p₀.1| + 2) C.clock_eq C.readout_eq p₀.2 hCap hz hx.1 hI
      refine Prod.ext ((P.principal_native p₀ hp₀ (s, t) hz x hx.1).trans ?_)
        ((P.zeroth_native p₀ hp₀ (s, t) hz x hx.1).trans ?_)
      · rw [C.background_jet (s, t) hzC]
        exact hg.symm
      · rw [C.background_jet (s, t) hzC]
        exact hf.symm
    exact compactLimit_eq_of_continuousOn
      (G := G) (H := H) (a := (β, x)) (f := fun s ↦ (C.background (s, t), x))
      hG hH ⟨hD, hx.1⟩ hx.2 hβx hInDomain hEventually hEq
  have hZ : (fun x : Fibre ↦ (G (β, x)).2) =ᶠ[𝓝 0]
      (fun x ↦ (H (β, x)).2) :=
    hPair.mono fun _ h ↦ congrArg Prod.snd h
  exact ⟨congrArg Prod.fst hPair.self_of_nhds, hZ.fderiv_eq⟩

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection

