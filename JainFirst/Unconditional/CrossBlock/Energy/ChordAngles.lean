module

public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds
public import JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
public import JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
public import JainFirst.Native.StripAnalysis.StripUnitaryPairAxialIndex
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryFrameIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds

/-!
# Prescribed end angles at the actual chord points of the fixed cylinder

At an actual chord point the two literal tangent planes of the lower and upper embeddings are read in
the measured Euclidean coordinates of a physical frame. Any two such readings at the same point are
identified by one unitary (`exists_mixedStageCobordismRelativeUnitaryComparison`). Hence one fixed angle
family per point serves every reading: each reading has unitary end frames with exactly these angles in
an oriented factorization. The angles are chosen once from one reading; nothing about strips, classes or
indices is involved.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "MatR" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)
local notation "End" d:max => (edge d, stripTransportMidpoint)

attribute [local instance] complexEuclideanRealInnerProduct

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- One measured reading of the two actual tangent planes at a chord point: a physical frame of a
compactified square at one of its two end faces, a Euclidean normal form of that frame, and the preimages
of the end point in both embeddings. -/
structure ChordReading (n : ℕ) {σ : SmoothTwoForm (Iₘ D) (Xₘ D)} (x : Xₘ D) where
  /-- The compactified square. -/
  map : C(Square, Xₘ D)
  /-- Its physical frame. -/
  frame : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) map
  /-- The Euclidean normal form. -/
  coords : (Rₘ D) ≃L[ℝ] H (n + 1)
  /-- The complex model change of the normal form. -/
  model : H (n + 1) ≃L[ℂ] (Fₘ D)
  /-- The Hermitian form of the measured space. -/
  form : SymplecticForm (H (n + 1))
  form_eq : ∀ v w, (inner ℂ v w).im = form v w
  round : mixedStageCobordismRelativeRoundReadout D frame
    (coords.trans (mixedStageCobordismRelativeEndpointRealReadout D model))
  /-- The end face read. -/
  side : Bool
  map_end : map (End side) = x
  area : ∀ v w, (inner ℂ (coords v) (coords w)).im =
    σ.eval₂ (map (End side)) (frame.frame (End side) v) (frame.frame (End side) w)
  lower : Bool → N₀
  upper : Bool → N₁
  lower_eq : j₀ (lower side) = map (End side)
  upper_eq : j₁ (upper side) = map (End side)
  transverse : Disjoint (mfderiv I₀ (Iₘ D) j₀ (lower side)).range
    (mfderiv I₁ (Iₘ D) j₁ (upper side)).range

namespace ChordReading

variable {D j₀ j₁} {n : ℕ} {σ : SmoothTwoForm (Iₘ D) (Xₘ D)} {x : Xₘ D}

/-- The measured image of the actual tangent plane with label `b`. -/
def plane (T : ChordReading D j₀ j₁ n (σ := σ) x) (b : Bool) : Submodule ℝ (H (n + 1)) :=
  mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ T.frame T.coords T.lower T.upper T.side b

theorem plane_lagrangian_disjoint (hσ : σ.IsNondegenerate) (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁) (T : ChordReading D j₀ j₁ n (σ := σ) x) :
    T.form.IsLagrangian (T.plane false) ∧ T.form.IsLagrangian (T.plane true) ∧
      Disjoint (T.plane false) (T.plane true) :=
  mixedStageCobordismRelativeEndpointPlanes_lagrangian_disjoint D j₀ j₁ T.frame T.coords hσ hL₀ hL₁
    T.side T.lower_eq T.upper_eq T.transverse T.form T.form_eq T.area

/-- Each reading has unitary frames of its two measured planes with an oriented end factorization. -/
theorem exists_factor (hσ : σ.IsNondegenerate) (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁) (T : ChordReading D j₀ j₁ n (σ := σ) x) :
    ∃ (Z : Bool → U (n + 1)) (L K : O (n + 1)) (q : Fin (n + 1) → ℝ),
      (∀ b, (Z b : Mat (n + 1)).realImage = T.plane b) ∧
      (L : MatR (n + 1)).det = 1 ∧ (K : MatR (n + 1)).det = 1 ∧
      (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
        unitaryTorusHom _ (fun i ↦ Circle.exp (-q i)) * stripOrthogonalComplexification K := by
  obtain ⟨h₀, h₁, hT⟩ := T.plane_lagrangian_disjoint hσ hL₀ hL₁
  have hLag (b : Bool) : T.form.IsLagrangian (T.plane b) := by
    cases b
    · exact h₀
    · exact h₁
  have hRank (b : Bool) : Module.finrank ℝ (T.plane b) = n + 1 := by
    have h := (hLag b).two_mul_finrank
    have hDim : Module.finrank ℝ (H (n + 1)) = 2 * (n + 1) := by
      rw [finrank_real_eq_two_mul_finrank_complex]
      simp
    rw [hDim] at h
    omega
  have hIso (b : Bool) (v : H (n + 1)) (hv : v ∈ T.plane b) (w : H (n + 1)) (hw : w ∈ T.plane b) :
      (inner ℂ v w).im = 0 :=
    (T.form_eq v w).trans (SymplecticForm.isIsotropic_iff.mp (hLag b).isIsotropic v hv w hw)
  obtain ⟨_, W, _, _, _, _, hW, _⟩ := exists_stripUnitaryFrames_of_plateau
    (fun b (_ : ℝ) ↦ T.plane b) (fun _ b ↦ T.plane b) (fun _ ↦ contDiff_const)
    (fun b _ ↦ hRank b) (fun b _ ↦ hIso b) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
  let Z (b : Bool) := W b false
  have hZ (b : Bool) : (Z b : Mat (n + 1)).realImage = T.plane b := hW b false
  have hTrans := stripUnitaryPair_end_transverse_of_boundaryFrames T.plane Z hZ hT
  obtain ⟨L, K, q, hL, hK, hF⟩ := exists_stripUnitaryEnd_oriented_factor ((Z false)⁻¹ * Z true) hTrans
  exact ⟨Z, L, K, q, hZ, hL, hK, hF⟩

/-- Two readings at the same point are related by one unitary, on both planes. -/
theorem exists_unitary_map_plane (T T' : ChordReading D j₀ j₁ n (σ := σ) x) :
    ∃ V : U (n + 1), ∀ b, (T.plane b).map
      ((UnitaryGroup.toLinearIsometryEquiv V).toLinearEquiv.restrictScalars ℝ).toLinearMap = T'.plane b := by
  have hq : T.map (End T.side) = T'.map (End T'.side) := T.map_end.trans T'.map_end.symm
  obtain ⟨V, hV⟩ := exists_mixedStageCobordismRelativeUnitaryComparison D T.frame T'.frame
    (End T.side) (End T'.side) T.coords T'.coords T.model T'.model T.round T'.round hq σ T.area T'.area
  refine ⟨V, fun b ↦ ?_⟩
  have hp₀ : T.lower T.side = T'.lower T'.side :=
    j₀.isEmbedding.injective (T.lower_eq.trans (hq.trans T'.lower_eq.symm))
  have hp₁ : T.upper T.side = T'.upper T'.side :=
    j₁.isEmbedding.injective (T.upper_eq.trans (hq.trans T'.upper_eq.symm))
  let W := (UnitaryGroup.toLinearIsometryEquiv V).toContinuousLinearEquiv
  have key : ∀ (p p' : N₀) (r r' : N₁), p = p' → r = r' →
      (ite (b = true)
        (show Submodule ℝ (Rₘ D) from (mfderiv I₁ (Iₘ D) j₁ r).range)
        (show Submodule ℝ (Rₘ D) from (mfderiv I₀ (Iₘ D) j₀ p).range) : Submodule ℝ (Rₘ D)) =
      ite (b = true)
        (show Submodule ℝ (Rₘ D) from (mfderiv I₁ (Iₘ D) j₁ r').range)
        (show Submodule ℝ (Rₘ D) from (mfderiv I₀ (Iₘ D) j₀ p').range) := by
    rintro p p' r r' rfl rfl
    rfl
  let P : Submodule ℝ (Rₘ D) := ite (b = true)
    (show Submodule ℝ (Rₘ D) from (mfderiv I₁ (Iₘ D) j₁ (T.upper T.side)).range)
    (show Submodule ℝ (Rₘ D) from (mfderiv I₀ (Iₘ D) j₀ (T.lower T.side)).range)
  have hP' : P = ite (b = true)
      (show Submodule ℝ (Rₘ D) from (mfderiv I₁ (Iₘ D) j₁ (T'.upper T'.side)).range)
      (show Submodule ℝ (Rₘ D) from (mfderiv I₀ (Iₘ D) j₀ (T'.lower T'.side)).range) :=
    key _ _ _ _ hp₀ hp₁
  have h := mixedStageCobordismRelativeComparison_map_plane D T.frame T'.frame (End T.side) (End T'.side)
    T.coords T'.coords W hV P
  rw [Submodule.comap_equiv_eq_map_symm (T.frame.frame (End T.side)).toLinearEquiv,
    Submodule.comap_equiv_eq_map_symm (T'.frame.frame (End T'.side)).toLinearEquiv] at h
  rw [ChordReading.plane, ChordReading.plane]
  change (P.map ((T.frame.frame (End T.side)).symm.trans T.coords).toLinearMap).map
      (W.toLinearMap.restrictScalars ℝ) =
    (ite (b = true)
      (show Submodule ℝ (Rₘ D) from (mfderiv I₁ (Iₘ D) j₁ (T'.upper T'.side)).range)
      (show Submodule ℝ (Rₘ D) from (mfderiv I₀ (Iₘ D) j₀ (T'.lower T'.side)).range)).map
        ((T'.frame.frame (End T'.side)).symm.trans T'.coords).toLinearMap
  have hFE : ((T.frame.frame (End T.side)).symm.trans T.coords).toLinearMap =
      T.coords.toLinearMap.comp (T.frame.frame (End T.side)).symm.toLinearEquiv.toLinearMap := rfl
  rw [hFE, Submodule.map_comp]
  refine h.trans ?_
  rw [← hP', ← Submodule.map_comp]
  rfl

end ChordReading

/-- **One prescribed angle family per actual chord point.** For every measured reading of the two
tangent planes at the point there are unitary end frames of the measured planes whose oriented end
factorization has exactly these angles. -/
theorem exists_chordAngles (n : ℕ) {σ : SmoothTwoForm (Iₘ D) (Xₘ D)} (hσ : σ.IsNondegenerate)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁) :
    ∃ q : Xₘ D → Fin (n + 1) → ℝ, ∀ (x : Xₘ D) (T : ChordReading D j₀ j₁ n (σ := σ) x),
      ∃ (Z : Bool → U (n + 1)) (L K : O (n + 1)),
        (∀ b, (Z b : Mat (n + 1)).realImage = T.plane b) ∧
        (L : MatR (n + 1)).det = 1 ∧ (K : MatR (n + 1)).det = 1 ∧
        (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
          unitaryTorusHom _ (fun i ↦ Circle.exp (-q x i)) * stripOrthogonalComplexification K := by
  classical
  have hRef (x : Xₘ D) : ∃ q : Fin (n + 1) → ℝ, ∀ T : ChordReading D j₀ j₁ n (σ := σ) x,
      ∃ (Z : Bool → U (n + 1)) (L K : O (n + 1)),
        (∀ b, (Z b : Mat (n + 1)).realImage = T.plane b) ∧
        (L : MatR (n + 1)).det = 1 ∧ (K : MatR (n + 1)).det = 1 ∧
        (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
          unitaryTorusHom _ (fun i ↦ Circle.exp (-q i)) * stripOrthogonalComplexification K := by
    by_cases h : Nonempty (ChordReading D j₀ j₁ n (σ := σ) x)
    · let T₀ := Classical.choice h
      obtain ⟨Z₀, L, K, q, hZ₀, hL, hK, hF⟩ := T₀.exists_factor hσ hL₀ hL₁
      refine ⟨q, fun T ↦ ?_⟩
      obtain ⟨V, hV⟩ := T₀.exists_unitary_map_plane T
      refine ⟨fun b ↦ V * Z₀ b, L, K, fun b ↦ ?_, hL, hK, ?_⟩
      · rw [realImage_unitary_mul, hZ₀]
        exact hV b
      · rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact hF
    · exact ⟨0, fun T ↦ (h ⟨T⟩).elim⟩
  choose q hq using hRef
  exact ⟨q, hq⟩

end JainFirst.Unconditional.CrossBlock
