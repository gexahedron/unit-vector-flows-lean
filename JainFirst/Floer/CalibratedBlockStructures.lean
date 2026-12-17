module

public import JainFirst.Floer.ConsecutiveBlockStructures
public import JainFirst.Floer.ProjectiveBlockStructures
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.ProjectiveBlockStructures
import all JainFirst.Floer.V4.Coherence
import all JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.SingleComponentBlockLayout
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates

/-! Exact readback of the projective compatible structure model at a marked component. -/

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n m : ℕ} {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
  {ds : ℕ → PolygonDomain (n + 1)} {d : PolygonDomain (m + 1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "expand" => ComponentBlockLayout.expandBlock (componentLimit_blockLayout hm hφ)

/-- The measured projective marks and actual finite centers of each expanded block. -/
def calibratedBlockStructureParameters (a b : Fin (n + 1)) (k : ℕ) :
    (Fin (n + 1) → ℂ) × (ConsecutiveMarkBlock (m + 1) → ℝ) :=
  let y := ComponentCalibration.coordinate d (ds k) a b
  (realBoundaryPoint ∘ y, fun B ↦ y (expand B).first)

/-- The limiting projective marks and finite centers read from the observed component. -/
def limitBlockStructureParameters (d : PolygonDomain (m + 1)) (π : Fin (n + 2) → Fin (m + 2)) :
    (Fin (n + 1) → ℂ) × (ConsecutiveMarkBlock (m + 1) → ℝ) :=
  (componentProjectiveMarks d π, fun B ↦ finiteCoordinate d B.first)

/-- The actual parameters converge even when exterior marks escape in the affine reference. -/
theorem calibratedBlockStructureParameters_tendsto {a b : Fin (n + 1)} (hab : a < b)
    (ha : π a.succ = (0 : Fin (m + 1)).succ) (hb : π b.succ = (Fin.last m).succ) :
    Tendsto (calibratedBlockStructureParameters hm hφ a b) atTop (𝓝 (limitBlockStructureParameters d π)) := by
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.2
    intro i
    exact ComponentCalibration.realBoundaryPoint_tendsto_cluster hm hφ hab ha hb i
  · apply tendsto_pi_nhds.2
    intro B
    have hc : π (expand B).first.succ = B.first.succ := by
      rw [ComponentBlockLayout.expandBlock_first]
      exact cluster_firstFiniteClusterIndex hφ.1 hφ.2.1 B.first
    exact ComponentCalibration.coordinate_tendsto_of_finite_cluster hm hφ hab ha hb
      (expand B).first B.first hc

/-- At the limit the signed compatible model is exactly the observed stable block structure. -/
theorem projectiveBlockStructure_limit_eq (P : O → O → StripData form) (h₀ : form.Compatible J₀)
    {z : ℂ} (hz : z ∈ d.surface) :
    projectiveBlockStructure P Y h₀ d expand (limitBlockStructureParameters d π,z) =
      blockStructure P Y h₀ d z := by
  let q := (limitBlockStructureParameters d π,z)
  have hMask (B : ConsecutiveMarkBlock (m + 1)) : projectiveBlockStructureMask d expand q B =
      blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) :=
    componentLimit_projectiveBlockMask_eq hm hφ B _ (outputHalfPlaneCoordinate_ne_mark d hz B.first)
  have hSep (B C : ConsecutiveMarkBlock (m + 1)) (hBC : B ≠ C)
      (hB : projectiveBlockStructureMask d expand q B ≠ 0) : projectiveBlockStructureMask d expand q C = 0 := by
    rw [hMask C]
    apply blockMask_eq_zero_of_ne_active (coordinate_strictMono d)
      (fun i ↦ outputHalfPlaneCoordinate_ne_mark d hz i) hBC
    rwa [hMask B] at hB
  have hQ (B : ConsecutiveMarkBlock (m + 1)) : projectiveBlockStructureCandidate P Y d q B =
      (blockPairData P Y B).complexStructure.freezeSmooth (affineNeckTime d B.first z) := by
    unfold projectiveBlockStructureCandidate
    change (blockPairData P Y B).complexStructure.freezeSmooth
      (centeredReferenceTime d (finiteCoordinate d B.first) z) = _
    rw [centeredReferenceTime_coordinate, affineNeckTime_coordinate]
  change projectiveBlockStructure P Y h₀ d expand q = blockStructure P Y h₀ d z
  apply compatibleStructure_eq_of_cayley_eq h₀ (projectiveBlockStructure_compatible _ _ _ _ _ _)
    (blockStructure_compatible _ _ _ _ _)
  intro x
  rw [projectiveBlockStructure_cayley P Y h₀ d expand q hSep x, blockStructure_cayley P Y h₀ d hz x]
  simp only [hMask,hQ]

set_option maxHeartbeats 900000 in
/-- Exact positive source readback in any actual affine frame. This uses the same finite
projective formula on the observed blocks after all other parent weights vanish. -/
theorem projectiveBlockStructure_eq_of_affine_frame {r s : ℕ}
    (P : O → O → StripData form) (X' : Fin (r + 1) → O) (Y' : Fin (s + 1) → O)
    (h₀ : form.Compatible J₀) (p : PolygonDomain r) (e : PolygonDomain s)
    (ex : ConsecutiveMarkBlock s → ConsecutiveMarkBlock r) (hInj : Injective ex)
    (hPairs : ∀ B, blockPairData P X' (ex B) = blockPairData P Y' B)
    (g : DiscAutomorphism) (y : Fin r → ℝ) {a b : ℝ} (ha : 0 < a)
    (hMarks : ∀ j, finiteCoordinate p j = a * y j + b)
    (hFrame : ∀ w ∈ e.surface, outputHalfPlaneCoordinate p (g.toFun w) =
      (a : ℂ) * outputHalfPlaneCoordinate e w + (b : ℂ))
    {z : ℂ} (hz : z ∈ e.surface) (hp : g.toFun z ∈ p.surface)
    (hZero : ∀ B : ConsecutiveMarkBlock r, B ∉ range ex → blockMask y B (outputHalfPlaneCoordinate e z) = 0) :
    projectiveBlockStructure P Y' h₀ e ex ((realBoundaryPoint ∘ y, fun B ↦ y (ex B).first),z) =
      blockStructure P X' h₀ p (g.toFun z) := by
  classical
  let q : ProjectiveBlockStructureSource r s := ((realBoundaryPoint ∘ y, fun B ↦ y (ex B).first),z)
  let W := outputHalfPlaneCoordinate e z
  have hStrict : StrictMono y := by
    intro i j hij
    have h := coordinate_strictMono p hij
    rw [hMarks i,hMarks j,add_lt_add_iff_right] at h
    exact lt_of_not_ge fun hji ↦ (not_le_of_gt h) (mul_le_mul_of_nonneg_left hji ha.le)
  have hAvoid (j : Fin r) : W ≠ (y j : ℂ) := by
    intro h
    apply outputHalfPlaneCoordinate_ne_mark p hp j
    rw [hFrame z hz, hMarks j]
    change (a : ℂ) * W + (b : ℂ) = _
    rw [h]
    push_cast
    rfl
  have hMask (B : ConsecutiveMarkBlock r) :
      blockMask (finiteCoordinate p) B (outputHalfPlaneCoordinate p (g.toFun z)) = blockMask y B W := by
    rw [show finiteCoordinate p = fun i ↦ a * y i + b from funext hMarks,hFrame z hz]
    exact blockMask_affine _ _ _ ha _
  have hProjective (B : ConsecutiveMarkBlock s) : projectiveBlockStructureMask e ex q B =
      blockMask (finiteCoordinate p) (ex B) (outputHalfPlaneCoordinate p (g.toFun z)) := by
    rw [hMask (ex B)]
    exact projectiveBlockMask_real y (ex B) W hStrict (hAvoid (ex B).first)
  have hCandidate (B : ConsecutiveMarkBlock s) : projectiveBlockStructureCandidate P Y' e q B =
      (blockPairData P X' (ex B)).complexStructure.freezeSmooth (affineNeckTime p (ex B).first (g.toFun z)) := by
    have hT := affineNeckTime_pullback_centeredReference e p (ex B).first g
      ha hFrame (hMarks (ex B).first) hz
    change affineNeckTime p (ex B).first (g.toFun z) = centeredReferenceTime e (y (ex B).first) z at hT
    unfold projectiveBlockStructureCandidate
    change (blockPairData P Y' B).complexStructure.freezeSmooth (centeredReferenceTime e (y (ex B).first) z) = _
    rw [hPairs B, hT]
  have hSep (B C : ConsecutiveMarkBlock s) (hBC : B ≠ C) (hB : projectiveBlockStructureMask e ex q B ≠ 0) :
      projectiveBlockStructureMask e ex q C = 0 := by
    rw [hProjective C]
    apply blockMask_eq_zero_of_ne_active (coordinate_strictMono p)
      (fun i ↦ outputHalfPlaneCoordinate_ne_mark p hp i) (hInj.ne hBC)
    rwa [hProjective B] at hB
  change projectiveBlockStructure P Y' h₀ e ex q = blockStructure P X' h₀ p (g.toFun z)
  apply compatibleStructure_eq_of_cayley_eq h₀ (projectiveBlockStructure_compatible _ _ _ _ _ _)
    (blockStructure_compatible _ _ _ _ _)
  intro x
  rw [projectiveBlockStructure_cayley P Y' h₀ e ex q hSep x, blockStructure_cayley P X' h₀ p hp x]
  let F (B : ConsecutiveMarkBlock r) :=
    blockMask (finiteCoordinate p) B (outputHalfPlaneCoordinate p (g.toFun z)) •
      (J₀.almostComplexStructureAt x).cayley (((blockPairData P X' B).complexStructure.freezeSmooth
        (affineNeckTime p B.first (g.toFun z))).almostComplexStructureAt x)
  simp only [hProjective,hCandidate]
  change ∑ B, F (ex B) = ∑ B, F B
  symm
  calc
    ∑ B, F B = ∑ B ∈ Finset.univ.image ex, F B := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro B _ hB
      have hB' : B ∉ range ex := fun ⟨i,hi⟩ ↦ hB (Finset.mem_image.2 ⟨i,Finset.mem_univ _,hi⟩)
      have hzB : blockMask y B W = 0 := hZero B hB'
      simp only [F, hMask, hzB, zero_smul]
    _ = _ := Finset.sum_image hInj.injOn

/-- In the measured calibration the same projective model reads the literal parent field. -/
theorem projectiveBlockStructure_calibrated_eq (P : O → O → StripData form) (h₀ : form.Compatible J₀)
    {a b : Fin (n + 1)} (hab : a < b) (k : ℕ) {z : ℂ} (hz : z ∈ d.surface)
    (hp : (ComponentCalibration.gauge hm d (ds k) a b hab).toFun z ∈ (ds k).surface)
    (hZero : ∀ B : ConsecutiveMarkBlock (n + 1), B ∉ range expand →
      blockMask (ComponentCalibration.coordinate d (ds k) a b) B (outputHalfPlaneCoordinate d z) = 0) :
    projectiveBlockStructure P Y h₀ d expand (calibratedBlockStructureParameters hm hφ a b k,z) =
      blockStructure P X h₀ (ds k) ((ComponentCalibration.gauge hm d (ds k) a b hab).toFun z) :=
  projectiveBlockStructure_eq_of_affine_frame P X Y h₀ (ds k) d expand
    (componentLimit_blockLayout hm hφ).expandBlock_injective
    (fun B ↦ congrArg (fun s : O × O ↦ P s.1 s.2) (componentLimit_expandBlock_labels hm hφ B))
    (ComponentCalibration.gauge hm d (ds k) a b hab) (ComponentCalibration.coordinate d (ds k) a b)
    (ComponentCalibration.affine hm d (ds k) a b hab).scale_pos
    (fun j ↦ (ComponentCalibration.affine_coordinate hm d (ds k) a b hab j).symm)
    (fun _ hw ↦ ComponentCalibration.gauge_outputHalfPlaneCoordinate hm d (ds k) a b hab hw) hz hp hZero

end JainFirst.NativeInterface.V2

