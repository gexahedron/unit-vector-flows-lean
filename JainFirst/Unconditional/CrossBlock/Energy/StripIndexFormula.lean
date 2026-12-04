module

public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex
public import JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel
public import JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanNormalForm
public import JainFirst.Unconditional.CrossBlock.Energy.ChordAngles
public import JainFirst.Unconditional.CrossBlock.Energy.ChordSquare
import all JainFirst.Unconditional.CrossBlock.Energy.ChordAngles
import all JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSignedIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison

/-!
# The full index of one actual strip of the fixed cylinder

For every actual strip `u` and its selected original section family, the selected zero-weight physical
index is the winding of a determinant square of `u` with the actual sections on the horizontal sides and
fixed chord paths on the vertical faces, plus a correction at the output chord point minus the same
correction at the input chord point (`exists_stripChordSquare_index`). The correction depends only on the
chord point: it is built from the prescribed end angles of `exists_chordAngles` and the fixed chord path.

The proof reads the index from the existing cylinder index theory and does not assume it:
`mixedStageCobordismRelativeActualZeroWeightIndex_eq_round` (selected reference = native round operator at
weight zero), `exists_mixedStageCobordismRelativeActualMeasuredModel` (measured Euclidean end model with the
same index), `StripEuclideanEndModel.exists_prescribedBoundaryAngle` (absolute index with prescribed end
angles), and the determinant square identities of `ChordSquare.lean`, with the actual tangent planes of the
sections supplied by `mixedStageCobordismRelativeComplexFrame_map_tracePlane`.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Matrix Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold unitInterval

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.TrineThomChain

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "MatR" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance stripIndexFormulaExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- The prescribed end angles at the chord points, as produced by `exists_chordAngles`. -/
def PrescribedChordAngles {n : ℕ} (q : Xₘ D → Fin (n + 1) → ℝ) : Prop :=
  ∀ (x : Xₘ D) (T : ChordReading D j₀ j₁ n («σ» := nativeForm D) x),
    ∃ (Z : Bool → U (n + 1)) (L K : O (n + 1)),
      (∀ b, (Z b : Mat (n + 1)).realImage = T.plane b) ∧
      (L : MatR (n + 1)).det = 1 ∧ (K : MatR (n + 1)).det = 1 ∧
      (Z false)⁻¹ * Z true = stripOrthogonalComplexification L *
        unitaryTorusHom _ (fun i ↦ Circle.exp (-q x i)) * stripOrthogonalComplexification K

variable {D}

/-- The end correction at a chord point: the endpoint modal count and the prescribed angles of
`q`, and the swept angle of the fixed chord path. It depends only on the point. -/
def chordCorrection {L : Bool → Set (Xₘ D)} (C : MixedStageCobordismRelativeSections D L) {n : ℕ}
    (q : Xₘ D → Fin (n + 1) → ℝ) (x : Xₘ D) : ℝ :=
  ((∑ i, ⌊-q x i / Real.pi⌋ : ℤ) : ℝ) * (2 * Real.pi) + 2 * (∑ i, q x i) + chordAngle C x

variable (D)
variable {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))
  (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P))
  (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D
    (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)),
    C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)),
    C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  {A : StripData (nativeForm D)}

include hj₀ hj₁ hC₀ hC₁ in
/-- **Per-strip index formula.** The selected zero-weight index of an actual strip is the winding of an
actual determinant square of the strip with fixed chord faces, plus the correction at the output chord
point minus the correction at the input chord point. -/
theorem exists_stripChordSquare_index
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {n : ℕ} (hn : n + 1 = Module.finrank ℂ (Fₘ D)) (q : Xₘ D → Fin (n + 1) → ℝ)
    (hq : PrescribedChordAngles D j₀ j₁ q)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output)
    {h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀} {h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁}
    {r η : ℝ} (Uf : MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u h₀ h₁ r η) :
    ∃ f : squareBoundaryPair ⟶ thomPair ℂ (DetCore D).Fiber,
      (∀ z, (TopPair.Hom.fst f z).proj = u.map z) ∧
      (∀ s, TopPair.Hom.fst f (s, 0) =
        (⟨u.map (s, 0), C.value false (u.map (s, 0))⟩ : (DetCore D).TotalSpace)) ∧
      (∀ s, TopPair.Hom.fst f (s, 1) =
        (⟨u.map (s, 1), C.value true (u.map (s, 1))⟩ : (DetCore D).TotalSpace)) ∧
      (∀ t, TopPair.Hom.fst f (0, t) = chordPath C (output.val chordStart) t) ∧
      (∀ t, TopPair.Hom.fst f (1, t) = chordPath C (input.val chordStart) t) ∧
      (Uf.reference.linearization.index : ℝ) * (2 * Real.pi) =
        (complexLineSectionWinding f orientedSquareRelativeClass : ℝ) * (2 * Real.pi) +
          chordCorrection C q (output.val chordStart) - chordCorrection C q (input.val chordStart) := by
  classical
  let F := Uf.frame
  let PF := Uf.profile
  obtain ⟨n', g, a, Ω, hn', _, hFR, hΩ, hΩC, hJg, hgω⟩ :=
    exists_mixedStageCobordismRelativeEuclideanNormalForm D F PF.e PF.round PF.area
  have hnn : n = n' := by omega
  subst hnn
  have hstart : chordStart = (0 : I) := Subtype.ext rfl
  have hfinish : chordFinish = (1 : I) := Subtype.ext rfl
  -- the two chord points
  let ch (b : Bool) := if b then input else output
  let x (b : Bool) : Xₘ D := (ch b).val chordStart
  have hMid (b : Bool) : u.map (side b, mid) = x b := by
    cases b
    · exact (u.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output mid)
    · exact (u.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input mid)
  have hFace (b : Bool) (t : ChordInterval) : u.map (side b, t) = u.map (side b, mid) := by
    cases b
    · exact ((u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)).trans
        (hMid false).symm
    · exact ((u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)).trans
        (hMid true).symm
  have hp (b : Bool) : ∃ p, j₀ p = x b :=
    Set.mem_range.mp (mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (ch b).property.1)
  have hp' (b : Bool) : ∃ p, j₁ p = x b := by
    obtain ⟨p, hp⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (ch b).property.2.1)
    exact ⟨p, hp.trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero (ch b) chordFinish)⟩
  choose p₀ hp₀ using hp
  choose p₁ hp₁ using hp'
  have hpu₀ (b : Bool) : j₀ (p₀ b) = u.map (side b, mid) := (hp₀ b).trans (hMid b).symm
  have hpu₁ (b : Bool) : j₁ (p₁ b) = u.map (side b, mid) := (hp₁ b).trans (hMid b).symm
  have hT (b : Bool) : Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ b)).range :=
    (hTrans (ch b) (p₀ b) (p₁ b) (hp₀ b) (hp₁ b)).disjoint
  -- the selected reference index is the native round index at weight zero
  obtain ⟨_, hRound, hI⟩ := mixedStageCobordismRelativeActualZeroWeightIndex_eq_round D j₀ j₁ u hZero F PF
    (hω D).isNondegenerate hL₀ hL₁ h₀ h₁ Uf.reference p₀ p₁ hpu₀ hpu₁ hT
  -- the measured Euclidean end model
  let J₀ : (Rₘ D) →L[ℝ] (Rₘ D) := (mixedStageCobordismRelativeCommonRound D F).toLinearMap.toContinuousLinearMap
  have hJ₀ (v : Rₘ D) : g (J₀ v) = stripEuclideanPrincipal (n + 1) (g v) :=
    (hJg v).trans (AlmostComplexStructure.ofComplexModule_apply _).symm
  obtain ⟨⟨M⟩, hM⟩ := exists_mixedStageCobordismRelativeActualMeasuredModel D j₀ j₁ F g Ω
    (hω D).isNondegenerate hΩ hgω hL₀ hL₁ h₀ h₁ u.smooth PF.rate_pos hFace PF.readout PF.matrix
    p₀ p₁ hpu₀ hpu₁ J₀ hJ₀ 0 hRound
  -- end data
  let Q' := mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ F g p₀ p₁
  have hE (d : Bool) := mixedStageCobordismRelativeEndpointPlanes_lagrangian_disjoint D j₀ j₁ F g
    (hω D).isNondegenerate hL₀ hL₁ d (hpu₀ d) (hpu₁ d) (hT d) Ω hΩ (hgω (side d, mid))
  have hQLag (d b : Bool) : Ω.IsLagrangian (Q' d b) := by
    cases b
    · exact (hE d).1
    · exact (hE d).2.1
  obtain ⟨κ, hκ, hInv⟩ := exists_mixedStageCobordismRelativeEndpointPlaneGap Ω hΩC Q' hQLag
    (fun d ↦ (hE d).2.2)
  -- the prescribed end frames at the two chord points
  let T (d : Bool) : ChordReading D j₀ j₁ n («σ» := nativeForm D) (x d) :=
    { map := u.map, frame := F, coords := g, model := a, form := Ω, form_eq := hΩ, round := hFR,
      «side» := d, map_end := hMid d, area := hgω (side d, mid), lower := p₀, upper := p₁,
      lower_eq := hpu₀ d, upper_eq := hpu₁ d, transverse := hT d }
  choose Zd Ld Kd hZd _ _ hFd using fun d ↦ hq (x d) (T d)
  obtain ⟨E, hEc, hEP, hIdx⟩ := JainFirst.Unconditional.CrossBlock.StripEuclideanEndModel.exists_prescribedBoundaryAngle hΩ hΩC M
    hQLag le_rfl hκ hInv
    (fun b d ↦ Zd d b) Ld Kd (fun d ↦ q (x d)) (fun b d ↦ hZd d b) hFd
  -- the determinant square
  let e' := g.trans (mixedStageCobordismRelativeEndpointRealReadout D a)
  let Φ := mixedStageCobordismRelativeComplexFrame D F e' hFR
  have hΦ := continuous_mixedStageCobordismRelativeComplexFrame D F e' hFR
  have hΦend (b : Bool) (t : I) : Φ (side b, t) = Φ (side b, 0) :=
    (mixedStageCobordismRelativeComplexFrame_eq_of_matrix_eq D F e' hFR
      ((hFace b t).trans (hFace b 0).symm) (((PF.matrix b).1 t).trans ((PF.matrix b).1 0).symm))
  have hu₀ (s : I) : u.map (s, 0) ∈ stripLabels (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest) false := by
    rw [← hstart]
    exact u.atLower s
  have hu₁ (s : I) : u.map (s, 1) ∈ stripLabels (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest) true := by
    rw [← hfinish]
    exact u.atUpper s
  have hx₀ (t : I) : u.map (0, t) = x false := by
    rw [← hstart]
    exact (hFace false t).trans (hMid false)
  have hx₁ (t : I) : u.map (1, t) = x true := by
    rw [← hfinish]
    exact (hFace true t).trans (hMid true)
  obtain ⟨f, hpf, hs₀, hs₁, hf₀, hf₁⟩ :=
    exists_chordSquare C u.map Φ hΦ hu₀ hu₁ (x false) (x true) hx₀ hx₁
  have hΦ₀ (t : I) : Φ (0, t) = Φ (0, 0) := by
    have h := hΦend false t
    rw [show (side false) = (0 : I) from hstart] at h
    exact h
  have hΦ₁ (t : I) : Φ (1, t) = Φ (1, 0) := by
    have h := hΦend true t
    rw [show (side true) = (1 : I) from hfinish] at h
    exact h
  have hpv (z : I × I) : (TopPair.Hom.fst f z).proj =
      (squaredDeterminantFrame (mixedStageCobordismRelativeComplexCore D) u.map Φ hΦ z).proj := hpf z
  have hWind := chordSquare_winding C u.map Φ hΦ f hpv (x false) (x true) hΦ₀ hΦ₁ hf₀ hf₁
  -- the actual tangent planes carried by the frame
  have hPlane (b : Bool) (s : ℝ) (hmem : u.map (stripParameter s, if b then 1 else 0) ∈
      stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest) b) :
      ((mixedStageCobordismRelativeMeasuredTracePlanes D j₀ j₁ F g h₀ h₁ b s).map
        (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
        ((Φ (stripParameter s, if b then 1 else 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        C.plane b ⟨u.map (stripParameter s, if b then 1 else 0), hmem⟩ := by
    have h := mixedStageCobordismRelativeComplexFrame_map_tracePlane D F e' hFR j₀ j₁ C hC₀ hC₁
      u.atLower u.atUpper h₀ h₁ b s
    have hcomp : (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁ b s).map e'.toLinearMap =
        (mixedStageCobordismRelativeMeasuredTracePlanes D j₀ j₁ F g h₀ h₁ b s).map
          (a.toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
      change (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁ b s).map
          ((mixedStageCobordismRelativeEndpointRealReadout D a).toLinearMap.comp g.toLinearMap) =
        ((cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁ b s).map g.toLinearMap).map
          (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)
      rw [Submodule.map_comp]
      rfl
    rw [hcomp] at h
    cases b
    · exact h
    · exact h
  have hHor := chordSquare_horizontalAngle C u.map Φ hΦ f hpv a E hEc
    (mixedStageCobordismRelativeMeasuredTracePlanes D j₀ j₁ F g h₀ h₁) hu₀ hu₁ hs₀ hs₁ hEP
    (fun s ↦ hPlane false s _) (fun s ↦ hPlane true s _)
  refine ⟨f, hpf, hs₀, hs₁, hf₀, hf₁, ?_⟩
  have hIndex : (Uf.reference.linearization.index : ℝ) =
      ((stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) 0
        (mixedStageCobordismRelativeMeasuredTracePlanes D j₀ j₁ F g h₀ h₁) 4).index : ℝ) := by
    rw [hI, hM]
    rfl
  have hModal : ((∑ i, (⌊-q (x false) i / Real.pi⌋ - ⌊-q (x true) i / Real.pi⌋) : ℤ) : ℝ) =
      ((∑ i, ⌊-q (x false) i / Real.pi⌋ : ℤ) : ℝ) - ((∑ i, ⌊-q (x true) i / Real.pi⌋ : ℤ) : ℝ) := by
    rw [Finset.sum_sub_distrib]
    push_cast
    ring
  rw [hHor] at hWind
  rw [hIndex]
  change _ = _ + chordCorrection C q (x false) - chordCorrection C q (x true)
  unfold chordCorrection
  rw [hModal] at hIdx
  linarith

end JainFirst.Unconditional.CrossBlock
