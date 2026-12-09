module

public import JainFirst.Pairwise.TrineSpatialCappedPhase
public import JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryFrameIndex
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm

/-!
# The exact determinant-phase integer of the actual trine derivative

The physical normalized readout determines an actual Fredholm operator on
the original growing weighted completion. Freezing its exponentially
convergent planes gives a complex gauge tending to the identity and honest
unitary frames of the corrected planes. The retained determinant phase
then computes the full integer of this same operator.

This establishes the analytic integer formula. It does not identify the
resulting capped phase with the signed polygon class, and it does not
assert index additivity for a broken strip.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Pt" => ℝ × ℝ
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "edge" b:max => (ite (b = true) chordFinish chordStart : ChordInterval)
local notation "J₀" => triangleProductStructure
local instance trineCappedPhaseIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)

/-- A full integer realization retaining the actual physical planes, the
small-at-infinity complex correction, and its literal boundary frames.
Both completed operators use the same weight. -/
def TrineSpatialCappedPhaseIndexRealization (δ : ℝ) (index : ℤ) : Prop :=
  ∃ (A : Pt → H →L[ℝ] H) (U : Bool → ℝ → U₃) (W : Bool → Bool → U₃)
    (r N γ : ℝ),
    0 < r ∧ 0 ≤ N ∧ 0 < γ ∧
    ContDiff ℝ ∞ A ∧ (∀ z, (A z).IsInvertible) ∧
    (∀ z x, A z (Complex.I • x) = Complex.I • A z x) ∧
    (∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ N * Real.exp (-γ * |s|)) ∧
    (∀ b, ContDiff ℝ ∞ (fun s ↦ (U b s : Mat))) ∧
    (∀ b s, (U b s : Mat).realImage =
      (R.planes b s).map (A (s, if b then 1 else 0)).toLinearMap) ∧
    (∀ b d, (W b d : Mat).realImage = R.endPlanes (!d) b) ∧
    (∀ b (d : Bool) s, (if d then r ≤ s else s ≤ -r) → U b s = W b d) ∧
    (stripUnitaryPairOperator U δ).IsFredholm ∧
    (stripUnitaryPairOperator U δ).index = index ∧
    (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R.planes 4).IsFredholm ∧
    (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R.planes 4).index = index ∧
    TrineBoundaryPhaseIndexRealization U W (max r 1) index

/-- Actual end decay and the common invertibility interval construct the
full integer determinant realization of the physical normalized operator. -/
theorem TrineSpatialHeightModelReadout.fredholm_cappedPhaseIndex
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    {κ δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hTrans : ∀ out, Disjoint (R.endPlanes out false) (R.endPlanes out true))
    (hInv : ∀ (out : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ R.endPlanes out j) 4).IsInvertible) :
    TrineSpatialCappedPhaseIndexRealization R δ
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ R.planes 4).index := by
  let C := trineSpatialIndexNativeNormalizedFrame u.map T R.frame
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hArea := trineSpatialIndexNativeNormalizedFrame_area_of_model
    u.map T R.frame form hform R.area
  have hSmooth : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T C) Floer.closedStrip := by
    refine R.smooth.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout u.map T C
      (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hEnd (out j : Bool) : ∀ᶠ s in (if out then atBot else atTop : Filter ℝ),
      trineMaslovSpatialReadout u.map T C (stripParameter s, edge j) =
        trineMaslovSpatialReadout u.map T C (side out, edge j) := by
    simpa only [C, trineMaslovSpatialReadout_nativeNormalizedFrame] using R.boundaryPlateau out j
  obtain ⟨hProj, hTail⟩ := trineSpatial_actualNormalizedProjectionData u T C hCert hγ hDecay
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha hSmooth hEnd
  let Q := fun d j ↦ R.endPlanes (!d) j
  have hQLag (d j : Bool) : form.IsLagrangian (Q d j) :=
    trineSpatialIndexNormalizedLimitPlanes_lagrangian u.map T C (trineMaslovStripSupport u)
      form hArea (!d) j
  have hPLag := trineMaslovNormalizedPlanes_lagrangian u.map T C
    (trineMaslovStripSupport u) form hArea
  have hInv₀ (d : Bool) :
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ (fun j _ ↦ Q d j) 4).IsInvertible :=
    hInv (!d) δ ((abs_of_nonneg hδ).symm ▸ hδκ)
  let M := trineSpatial_euclideanEndModel_of_projectionDecay_and_endInverses (n := 2)
    form hform R.planes Q hPLag hQLag hProj (fun d ↦ hTrans (!d)) γ hγ hTail δ hδ hInv₀
  have hFred := M.fredholm
  obtain ⟨A, U, W, r, N, hr, hN, hA, hAi, hAJ, hNear, hU, hUP, hWQ, hPlateau, hFU, hIU⟩ :=
    exists_stripEuclidean_movingBoundary_frame_index form hform
      (trineMaslovStandard_compatible form hform) R.planes Q hPLag hQLag hProj
      hγ hTail hδ hFred
  have hTransW (d : Bool) : Disjoint (realSubspace (Fin 3))
      (((W false d)⁻¹ * W true d : U₃) : Mat).realImage :=
    stripUnitaryPair_end_transverse_of_boundaryFrames (Q d) (fun b ↦ W b d)
      (fun b ↦ hWQ b d) (hTrans (!d))
  have hInvW (d : Bool) (η : ℝ) (hη : |η| < κ) :
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible :=
    (stripUnitaryPairOperator_properties_of_boundaryFrames (fun b _ ↦ Q d b)
      (fun b _ ↦ W b d) (fun b _ ↦ hWQ b d) η).2.2.mp (hInv (!d) η hη)
  have hPhase := trineBoundaryPhaseIndexRealization_of_plateau U hU W hδ hδκ
    hPlateau hTransW hInvW hFU
  rw [hIU] at hPhase
  exact ⟨A, U, W, r, N, γ, hr, hN, hγ, hA, hAi, hAJ, hNear, hU, hUP,
    hWQ, hPlateau, hFU, hIU, hFred, rfl, hPhase⟩

/-- The native nonlinear spatial section and its full weighted derivative
realize this exact integer on the same physical normalized model. -/
theorem TrineSpatialHeightModelReadout.actualSection_cappedPhaseIndex
    (ε : ℝ) (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
    {κ δ : ℝ} (hδ : 0 < δ) (hδκ : δ < κ)
    (hTrans : ∀ out, Disjoint (R.endPlanes out false) (R.endPlanes out true))
    (hInv : ∀ (out : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ R.endPlanes out j) 4).IsInvertible) :
    ∃ index : ℤ, TrineSpatialSectionHasIndex u T δ index ∧
      TrineSpatialCappedPhaseIndexRealization R δ index := by
  have hPhase := R.fredholm_cappedPhaseIndex hCert hγ hDecay ha hδ.le hδκ hTrans hInv
  have hFred := (R.fredholm_boundaryIndex hCert hγ hDecay ha hδ.le hδκ hTrans hInv).1
  have hRnd (out : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (w : TangentSpace I₃ (globalArcEndPoint (k out).1 (k out).2)) :
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint (k out).1 (k out).2) w =
        J₀ (globalArcEndPoint (k out).1 (k out).2) w := by
    obtain ⟨_, _, hp, hJ⟩ := hRound (k out)
    exact hJ t (Ioo_subset_Icc_self ht) _ hp w
  refine ⟨_, ?_, hPhase⟩
  rw [R.planes_eq_heightImagePlanes] at hFred ⊢
  exact trineSpatial_heightSection_has_normalizedIndex u T ε hH hCert hγ hDecay
    k ha hRnd R.frame R.smooth R.complex R.plateau hδ hFred

end JainFirst.Pairwise.TrineAmbient
