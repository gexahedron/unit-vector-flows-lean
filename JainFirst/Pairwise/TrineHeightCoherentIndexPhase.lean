module

public import JainFirst.Pairwise.TrineSpatialChordEndNormalization
public import JainFirst.Pairwise.TrineSpatialCoherentCappedPhase
public import JainFirst.Pairwise.TrineHeightSelectedIndexPhase
import all JainFirst.Pairwise.TrineSpatialChordEndNormalization
import all JainFirst.Pairwise.TrineSpatialCoherentCappedPhase
import all JainFirst.Pairwise.TrineSpatialCappedPhaseIndex
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex

/-!
# Coherent endpoint integers for every actual trine strip

One reference angle family is chosen for the four chords before the
compatible datum. The actual physical freezing correction, unitary
boundary frames, normalized readout, native full index, and common weight
are retained. The full integer is the fixed chord modal difference plus
the degree of the literal capped determinant loop using those angles.

This constructs coherent endpoint terms. Identifying the capped loop with
the signed geometric class and its chord prisms is a separate assertion.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Matrix.UnitaryGroup Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Pt" => ℝ × ℝ
local notation "J₀" => triangleProductStructure
local instance trineHeightCoherentIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The physical integer realization with a single reference
normalization of the four underlying chords. Every retained field belongs
to the same actual readout, freezing correction, frames, and weight. -/
def TrineSpatialCoherentPhaseIndexRealization
    {ε : ℝ} (E : TrineChordEndNormalization ε)
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)
    (δ : ℝ) (index : ℤ) : Prop :=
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
    TrineCoherentBoundaryPhaseIndexRealization U W (E.endAngles k) (max r 1) index

/-- The explicitly retained physical cap has the fixed output-minus-input
modal term, since the negative longitudinal end is the output chord. -/
theorem TrineCoherentBoundaryPhaseIndexRealization.chord_index_formula
    {ε : ℝ} {E : TrineChordEndNormalization ε} {k : Bool → Bool × Bool}
    {U : Bool → ℝ → U₃} {W : Bool → Bool → U₃} {r : ℝ} {index : ℤ}
    (h : TrineCoherentBoundaryPhaseIndexRealization U W (E.endAngles k) r index) :
    ∃ Γ : Path (1 : Circle) 1,
      (∀ t, Γ t =
        Circle.exp (-2 * trineBoundaryEndpointPhase (E.endAngles k) r (stripFrameTime r t)) *
          detCircle (U false (stripFrameTime r t)) ^ 2 *
            (detCircle (U true (stripFrameTime r t)) ^ 2)⁻¹) ∧
      index = E.modalIndex (k true) - E.modalIndex (k false) + Circle.degree Γ := by
  obtain ⟨_, _, _, _, _, Γ, _, _, _, _, _, _, _, hΓ, _, hIndex⟩ := h
  exact ⟨Γ, hΓ, by rwa [E.modalDifference k] at hIndex⟩

/-- An existing actual physical integer realization admits the coherent
normalization without changing its correction, boundary frames, readout,
or weight. The actual end inverses supply the only analytic input. -/
theorem trineSpatialCappedPhaseIndex_coherent
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)
    {ε : ℝ} (E : TrineChordEndNormalization ε)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    {κ δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hInv : ∀ (out : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ R.endPlanes out j) 4).IsInvertible)
    {index : ℤ} (hPhase : TrineSpatialCappedPhaseIndexRealization R δ index) :
    TrineSpatialCoherentPhaseIndexRealization E R δ index := by
  obtain ⟨A, U, W, r, N, γ, hr, hN, hγ, hA, hAi, hAJ, hNear, hU, hUP,
    hW, hPlateau, hFU, hIU, hFred, hIndex, _⟩ := hPhase
  have hPlanes (b d : Bool) :
      (E.frame (k (!d)) b : Mat).realImage = (W b d : Mat).realImage :=
    (E.planes_eq D hH input output u T k ha R (!d) b).trans (hW b d).symm
  have hInvW (d : Bool) (η : ℝ) (hη : |η| < κ) :
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible :=
    (stripUnitaryPairOperator_properties_of_boundaryFrames (fun b _ ↦ R.endPlanes (!d) b)
      (fun b _ ↦ W b d) (fun b _ ↦ hW b d) η).2.2.mp (hInv (!d) η hη)
  have hCoherent := trineCoherentBoundaryPhaseIndexRealization_of_prescribedEnds
    U hU W (fun b d ↦ E.frame (k (!d)) b)
    (fun d ↦ E.leftFactor (k (!d))) (fun d ↦ E.rightFactor (k (!d)))
    (E.endAngles k) hPlanes (fun d ↦ E.factor (k (!d)))
    hδ hδκ hPlateau hInvW hFU
  rw [hIU] at hCoherent
  exact ⟨A, U, W, r, N, γ, hr, hN, hγ, hA, hAi, hAJ, hNear, hU, hUP,
    hW, hPlateau, hFU, hIU, hFred, hIndex, hCoherent⟩

/-- For a fixed actual chord normalization, a common interval upgrades
every actual physical integer realization. The normalization and interval
precede the compatible datum, the strip and its chosen readout. -/
theorem exists_trineHeight_family_uniform_coherentPhase_of_normalization
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) (E : TrineChordEndNormalization ε) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (δ : ℝ), 0 ≤ δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
        (k : Bool → Bool × Bool)
        (_ha : ∀ (out : Bool) t, (if out then output else input).val t =
          globalArcEndPoint (k out).1 (k out).2)
        (R : TrineSpatialHeightModelReadout u T k) (index : ℤ),
        TrineSpatialCappedPhaseIndexRealization R δ index →
          TrineSpatialCoherentPhaseIndexRealization E R δ index := by
  obtain ⟨κ, hκ, hEnd⟩ := exists_trineSpatial_heightFamily_uniformEndGap ε hε hπ
  refine ⟨κ, hκ, fun D hH δ hδ hδκ input output u T k ha R index hPhase ↦ ?_⟩
  exact trineSpatialCappedPhaseIndex_coherent R E hH ha hδ hδκ
    (hEnd D hH input output u T k ha R).2 hPhase

/-- A fixed normalization of the four actual chords and one common
weight interval give a constructed coherent full integer for every
actual strip. No physical index, phase, or cap realization is supplied. -/
theorem exists_trineHeight_family_uniform_native_coherentPhase
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ E : TrineChordEndNormalization ε, ∃ κ > (0 : ℝ),
      ∀ (D : StripData trineProductForm)
        (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
        (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
          globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
            ∀ w : TangentSpace I₃ p,
              D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
        (δ : ℝ), 0 < δ → δ < κ →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output),
          ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
            (∀ i, SphereStripCertifiedTails
              (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
            ∃ (R : TrineSpatialHeightModelReadout u T
                (trineHeightEndLabels ε hε hπ hH input output)) (index : ℤ),
              TrineSpatialSectionHasIndex u T δ index ∧
                TrineSpatialCoherentPhaseIndexRealization E R δ index := by
  obtain ⟨E⟩ := exists_trineChordEndNormalization ε hε hπ
  obtain ⟨κ, hκ, hCoherent⟩ :=
    exists_trineHeight_family_uniform_coherentPhase_of_normalization ε hε hπ E
  obtain ⟨κ₀, hκ₀, hNative⟩ := exists_trineHeight_family_uniform_native_cappedPhase ε hε hπ
  refine ⟨E, min κ κ₀, lt_min hκ hκ₀,
    fun D hH hRound δ hδ hδκ input output u ↦ ?_⟩
  obtain ⟨T, hCert, R, index, hIndex, hPhase⟩ :=
    hNative D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _)) input output u
  exact ⟨T, hCert, R, index, hIndex,
    hCoherent D hH δ hδ.le (hδκ.trans_le (min_le_left _ _)) input output u T
      (trineHeightEndLabels ε hε hπ hH input output)
      (trineHeightEndLabels_apply ε hε hπ hH input output) R index hPhase⟩

end JainFirst.Pairwise.TrineAmbient
