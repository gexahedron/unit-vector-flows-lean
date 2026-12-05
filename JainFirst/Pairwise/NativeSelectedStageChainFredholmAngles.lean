module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholmModels
public import JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
public import JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
public import JainFirst.Native.StripAnalysis.StripUnitaryPairAxialIndex
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryFrameIndex

/-!
# Common geometric end angles for arbitrary retained proper-stage strips

The shared original chord chart is read in the actual physical product transport.
At a common full chord, the comparison of two such readings preserves the complex
structure and symplectic form, hence is unitary. A single prescribed angle family
therefore serves every reading of that chord, including opposite ends of two
successive strips. A second geometric construction simultaneously normalizes
all full endpoint frames. Neither construction uses an index or energy identity.
-/

@[expose] public noncomputable section

open Complex Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise

namespace JainFirst.Pairwise.NativeSelectedStageChainFredholm

open Floer Floer.V4 Floer.V4.StripProductTransport Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E)
local notation "Dt" => Dart E
local notation "Square" => ChordInterval × ChordInterval
local notation "SphereTarget" => Dt → UnitSphere
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "Iₛ" => sphereProductModel Dt
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "MatR" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "End" d:max => (mixedStageRelativeEdge d, stripTransportMidpoint)

attribute [local instance] complexEuclideanRealInnerProduct

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))} {stage : Finset E}

variable (c : mixedStageChord G data stage →
  JainFirst.Native.StripAnalysis.StripTransverseModel (Dart E → EuclideanSpace ℝ (Fin 2)))
variable (ψ : mixedStageChord G data stage →
  PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
    (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

/-- An actual Euclidean reading of the two shared chart planes at one full chord.
The map and frame are physical; the coordinates preserve both complex structure
and symplectic form. Lagrangianity is supplied by the actual end-model limit. -/
structure ChordReading
    {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
    (c : mixedStageChord G data stage → StripTransverseModel Fibre)
    (ψ : mixedStageChord G data stage → PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) SphereTarget Fibre ∞)
    (n : ℕ) (x : mixedStageChord G data stage) where
  map : C(Square, SphereTarget)
  frame : StripProductTransport map
  coords : Fibre ≃L[ℝ] H (n + 1)
  side : Bool
  point_eq : map (End side) = x.val chordStart
  point_mem : map (End side) ∈ ((ψ x).source : Set SphereTarget)
  complex : ∀ y, coords (modelStructure (u := map) y) = Complex.I • coords y
  symplectic : ∀ y z, (inner ℂ (coords y) (coords z)).im = modelSymplecticForm map y z
  lagrangian : ∀ b : Bool,
    ((modelSymplecticForm map).transport coords.toLinearEquiv).IsLagrangian
      (((c x).planes b 0).map
        ((((frame.tangentFromModel (End side)).trans
          (partialChartFrame (ψ x) (map (End side)) point_mem)).symm.trans coords).toLinearMap))

namespace ChordReading

variable {G c ψ} {n : ℕ} {x : mixedStageChord G data stage}

/-- The measured image of the original shared normalized chord plane. -/
def plane (T : ChordReading G c ψ n x) (b : Bool) : Submodule ℝ (H (n + 1)) :=
  ((c x).planes b 0).map
    ((((T.frame.tangentFromModel (End T.side)).trans
      (partialChartFrame (ψ x) (T.map (End T.side)) T.point_mem)).symm.trans T.coords).toLinearMap)

/-- The actual two chart planes remain transverse in every measured reading. -/
theorem transverse (T : ChordReading G c ψ n x) : Disjoint (T.plane false) (T.plane true) :=
  Submodule.disjoint_map
    ((((T.frame.tangentFromModel (End T.side)).trans
      (partialChartFrame (ψ x) (T.map (End T.side)) T.point_mem)).symm.trans T.coords).injective)
    (c x).transverse

/-- One measured reading admits a genuine oriented unitary end factorization. -/
theorem exists_factor (T : ChordReading G c ψ n x) :
    ∃ (Z : Bool → U (n + 1)) (L K : O (n + 1)) (q : Fin (n + 1) → ℝ),
      (∀ b, (Z b : Mat (n + 1)).realImage = T.plane b) ∧
      (L : MatR (n + 1)).det = 1 ∧ (K : MatR (n + 1)).det = 1 ∧
      (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
        unitaryTorusHom _ (fun j ↦ Circle.exp (-q j)) * stripOrthogonalComplexification K := by
  let Ω := (modelSymplecticForm T.map).transport T.coords.toLinearEquiv
  have hΩ (y z : H (n + 1)) : (inner ℂ y z).im = Ω y z := by
    obtain ⟨y, rfl⟩ := T.coords.surjective y
    obtain ⟨z, rfl⟩ := T.coords.surjective z
    exact (T.symplectic y z).trans
      (SymplecticForm.transport_apply_apply (modelSymplecticForm T.map) T.coords.toLinearEquiv y z).symm
  have hLag (b : Bool) : Ω.IsLagrangian (T.plane b) := T.lagrangian b
  have hRank (b : Bool) : Module.finrank ℝ (T.plane b) = n + 1 := by
    have h := (hLag b).two_mul_finrank
    have hDim : Module.finrank ℝ (H (n + 1)) = 2 * (n + 1) := by
      rw [finrank_real_eq_two_mul_finrank_complex]
      simp
    rw [hDim] at h
    omega
  have hIso (b : Bool) (y : H (n + 1)) (hy : y ∈ T.plane b)
      (z : H (n + 1)) (hz : z ∈ T.plane b) : (inner ℂ y z).im = 0 :=
    (hΩ y z).trans (SymplecticForm.isIsotropic_iff.mp (hLag b).isIsotropic y hy z hz)
  obtain ⟨_, W, _, _, _, _, hW, _⟩ := exists_stripUnitaryFrames_of_plateau
    (fun b (_ : ℝ) ↦ T.plane b) (fun _ b ↦ T.plane b) (fun _ ↦ contDiff_const)
    (fun b _ ↦ hRank b) (fun b _ ↦ hIso b) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
  let Z (b : Bool) := W b false
  have hZ (b : Bool) : (Z b : Mat (n + 1)).realImage = T.plane b := hW b false
  have hTrans := stripUnitaryPair_end_transverse_of_boundaryFrames T.plane Z hZ T.transverse
  obtain ⟨L, K, q, hL, hK, hF⟩ := exists_stripUnitaryEnd_oriented_factor ((Z false)⁻¹ * Z true) hTrans
  exact ⟨Z, L, K, q, hZ, hL, hK, hF⟩

/-- The actual common-point comparison is unitary on the complete model fibre. -/
theorem exists_unitary_comparison (T S : ChordReading G c ψ n x) :
    ∃ B : U (n + 1), ∀ y : Fibre,
      stripUnitaryComplexFrame B (T.coords y) =
        S.coords (modelComparison T.frame S.frame (End T.side) (End S.side) y) :=
  exists_unitary_modelComparison T.frame S.frame T.coords S.coords T.complex S.complex
    T.symplectic S.symplectic (T.point_eq.trans S.point_eq.symm)

/-- A common physical endpoint change transports both original chart planes. -/
theorem map_plane_of_comparison (T S : ChordReading G c ψ n x) (B : U (n + 1))
    (hB : ∀ y : Fibre, stripUnitaryComplexFrame B (T.coords y) =
      S.coords (modelComparison T.frame S.frame (End T.side) (End S.side) y)) (b : Bool) :
    (T.plane b).map ((stripUnitaryComplexFrame B).toLinearMap.restrictScalars ℝ) = S.plane b := by
  let A := (T.frame.tangentFromModel (End T.side)).trans
    (partialChartFrame (ψ x) (T.map (End T.side)) T.point_mem)
  let A' := (S.frame.tangentFromModel (End S.side)).trans
    (partialChartFrame (ψ x) (S.map (End S.side)) S.point_mem)
  have heq : T.map (End T.side) = S.map (End S.side) := T.point_eq.trans S.point_eq.symm
  have hc : ((stripUnitaryComplexFrame B).toLinearMap.restrictScalars ℝ).comp
      (A.symm.trans T.coords).toLinearMap = (A'.symm.trans S.coords).toLinearMap := by
    apply LinearMap.ext
    intro y
    change stripUnitaryComplexFrame B (T.coords (A.symm y)) = S.coords (A'.symm y)
    exact (hB (A.symm y)).trans (congrArg S.coords
      (modelComparison_chartInverse T.frame S.frame (ψ x) heq T.point_mem S.point_mem y))
  change (((c x).planes b 0).map (A.symm.trans T.coords).toLinearMap).map
    ((stripUnitaryComplexFrame B).toLinearMap.restrictScalars ℝ) =
      ((c x).planes b 0).map (A'.symm.trans S.coords).toLinearMap
  rw [← Submodule.map_comp, hc]

end ChordReading

/-- Prescribed geometric angles are chosen once per full original chord, before
any particular reading or either side of any strip is supplied. -/
theorem exists_chordAngles (n : ℕ) :
    ∃ q : mixedStageChord G data stage → Fin (n + 1) → ℝ,
      ∀ (x : mixedStageChord G data stage) (T : ChordReading G c ψ n x),
      ∃ (Z : Bool → U (n + 1)) (L K : O (n + 1)),
        (∀ b, (Z b : Mat (n + 1)).realImage = T.plane b) ∧
        (L : MatR (n + 1)).det = 1 ∧ (K : MatR (n + 1)).det = 1 ∧
        (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
          unitaryTorusHom _ (fun j ↦ Circle.exp (-q x j)) * stripOrthogonalComplexification K := by
  classical
  have hRef (x : mixedStageChord G data stage) : ∃ q : Fin (n + 1) → ℝ,
      ∀ T : ChordReading G c ψ n x,
      ∃ (Z : Bool → U (n + 1)) (L K : O (n + 1)),
        (∀ b, (Z b : Mat (n + 1)).realImage = T.plane b) ∧
        (L : MatR (n + 1)).det = 1 ∧ (K : MatR (n + 1)).det = 1 ∧
        (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
          unitaryTorusHom _ (fun j ↦ Circle.exp (-q j)) * stripOrthogonalComplexification K := by
    by_cases h : Nonempty (ChordReading G c ψ n x)
    · let R := Classical.choice h
      obtain ⟨Z₀, L, K, q, hZ₀, hL, hK, hF⟩ := R.exists_factor
      refine ⟨q, fun T ↦ ?_⟩
      obtain ⟨B, hB⟩ := R.exists_unitary_comparison T
      refine ⟨fun b ↦ B * Z₀ b, L, K, fun b ↦ ?_, hL, hK, ?_⟩
      · rw [realImage_unitary_mul, hZ₀]
        exact R.map_plane_of_comparison T B hB b
      · rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact hF
    · exact ⟨0, fun T ↦ (h ⟨T⟩).elim⟩
  choose q hq using hRef
  exact ⟨q, hq⟩

/-- Every full endpoint reading can be normalized to one common physical frame
per original chord. The stated coherence is a literal equality on all tangent
vectors, including comparisons between opposite strip ends. -/
theorem exists_chordUnitaryNormalization (n : ℕ) :
    ∃ B : ∀ x : mixedStageChord G data stage, ChordReading G c ψ n x → U (n + 1),
      ∀ (x : mixedStageChord G data stage) (T S : ChordReading G c ψ n x) (y : Fibre),
        stripUnitaryComplexFrame (B x T) (T.coords y) =
          stripUnitaryComplexFrame (B x S)
            (S.coords (modelComparison T.frame S.frame (End T.side) (End S.side) y)) := by
  classical
  have hRef (x : mixedStageChord G data stage) :
      ∃ B : ChordReading G c ψ n x → U (n + 1),
        ∀ (T S : ChordReading G c ψ n x) (y : Fibre),
          stripUnitaryComplexFrame (B T) (T.coords y) =
            stripUnitaryComplexFrame (B S)
              (S.coords (modelComparison T.frame S.frame (End T.side) (End S.side) y)) := by
    by_cases h : Nonempty (ChordReading G c ψ n x)
    · let R := Classical.choice h
      choose B hB using fun T : ChordReading G c ψ n x ↦ T.exists_unitary_comparison R
      refine ⟨B, fun T S y ↦ ?_⟩
      rw [hB T, hB S]
      congr 1
      apply (R.frame.tangentFromModel (End R.side)).injective
      rw [tangentFromModel_modelComparison, tangentFromModel_modelComparison,
        tangentFromModel_modelComparison]
    · exact ⟨fun T ↦ (h ⟨T⟩).elim, fun T ↦ (h ⟨T⟩).elim⟩
  choose B hB using hRef
  exact ⟨B, hB⟩

end JainFirst.Pairwise.NativeSelectedStageChainFredholm
