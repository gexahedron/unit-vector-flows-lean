module

public import JainFirst.Floer.SimplexMaskStructures
public import JainFirst.Floer.CalibratedBlockHamiltonians
public import JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios

/-! The actual compatible projective mask model on a signed source neighborhood. -/

open Bundle Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip MarkedAffineSplice ProjectiveBlock

set_option backward.isDefEq.respectTransparency false

/-- Every signed projective mask value remains in the real unit interval. -/
theorem projectiveBlockMask_mem_Icc {n : ℕ} (u : Fin n → ℂ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    projectiveBlockMask u B w ∈ Icc 0 1 := by
  have hN (i : Option (Fin n)) : projectiveNeighborFactor u B w i ∈ Icc 0 1 := by
    cases i with
    | none => exact ⟨zero_le_one, le_rfl⟩
    | some j => exact ⟨cutOff_nonneg _ _ _, cutOff_le_one _ _ _⟩
  have hW : cutOff (((8 : ℝ) / 15) ^ 2) (((2 : ℝ) / 3) ^ 2)
      (widthRatio w (u B.first) (u B.last)) ∈ Icc 0 1 :=
    ⟨cutOff_nonneg _ _ _, cutOff_le_one _ _ _⟩
  have hMul {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a * b ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa only [one_mul] using hb.2)⟩
  exact hMul (hMul hW (hN B.leftNeighbor)) (hN B.rightNeighbor)

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n m : ℕ} (P : O → O → StripData form) (Y : Fin (m + 1) → O)
  (h₀ : form.Compatible J₀) (d : PolygonDomain m) (expand : ConsecutiveMarkBlock m → ConsecutiveMarkBlock n)

/-- A signed parameter consists of projective finite marks and the real centers of the
observed expanded blocks, along with the source point. -/
abbrev ProjectiveBlockStructureSource (n m : ℕ) :=
  ((Fin n → ℂ) × (ConsecutiveMarkBlock m → ℝ)) × ℂ

def projectiveBlockStructureMask (q : ProjectiveBlockStructureSource n m) (B : ConsecutiveMarkBlock m) :=
  projectiveBlockMask q.1.1 (expand B) (outputHalfPlaneCoordinate d q.2)

def projectiveBlockStructureCandidate (q : ProjectiveBlockStructureSource n m) (B : ConsecutiveMarkBlock m) :=
  (blockPairData P Y B).complexStructure.freezeSmooth (centeredReferenceTime d (q.1.2 B) q.2)

/-- This formula is compatible on arbitrary signed inputs and uses the prescribed pair paths. -/
def projectiveBlockStructure (q : ProjectiveBlockStructureSource n m) : SmoothAlmostComplexStructure I M :=
  simplexMaskStructure h₀ (projectiveBlockStructureCandidate P Y d q) (fun _ ↦ MarkedAffineSplice.AffineEndRadii.freeze_compatible _ _)
    (projectiveBlockStructureMask d expand q) (fun _ ↦ projectiveBlockMask_mem_Icc _ _ _)

theorem projectiveBlockStructure_compatible (q : ProjectiveBlockStructureSource n m) :
    form.Compatible (projectiveBlockStructure P Y h₀ d expand q) := by
  unfold projectiveBlockStructure
  exact simplexMaskStructure_compatible _ _ _ _ _

/-- At a genuine point where the masks are disjoint, its Cayley coordinate is exactly the
literal masked sum of the corresponding pair paths. -/
theorem projectiveBlockStructure_cayley (q : ProjectiveBlockStructureSource n m)
    (hSep : ∀ B C, B ≠ C → projectiveBlockStructureMask d expand q B ≠ 0 → projectiveBlockStructureMask d expand q C = 0) (x : M) :
    (J₀.almostComplexStructureAt x).cayley
      ((projectiveBlockStructure P Y h₀ d expand q).almostComplexStructureAt x) =
      ∑ B, projectiveBlockStructureMask d expand q B • (J₀.almostComplexStructureAt x).cayley
        ((projectiveBlockStructureCandidate P Y d q B).almostComplexStructureAt x) := by
  unfold projectiveBlockStructure
  exact simplexMaskStructure_cayley_of_disjoint _ _ _ _ _ hSep x

/-- The signed formula is jointly smooth wherever the projective denominator conditions and
finite center conditions hold at the punctured source point. -/
theorem projectiveBlockStructure_contMDiffAt {p : ProjectiveBlockStructureSource n m × M}
    (hz : p.1.2 ∈ d.surface) (hGuards : ∀ B,
      radialDiff (outputHalfPlaneCoordinate d p.1.2) (p.1.1.1 (expand B).first) ≠ 0 ∧
        p.1.1.1 (expand B).last ≠ 1 ∧
        ∀ j, (expand B).IsNeighbor j → p.1.1.1 (expand B).first ≠ p.1.1.1 j)
    (hCenter : ∀ B, outputHalfPlaneCoordinate d p.1.2 ≠ (p.1.1.2 B : ℂ)) :
    ContMDiffAt (𝓘(ℝ,ProjectiveBlockStructureSource n m).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun q : ProjectiveBlockStructureSource n m × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((projectiveBlockStructure P Y h₀ d expand q.1).toEndomorphism q.2)) p := by
  unfold projectiveBlockStructure
  refine simplexMaskStructure_family_contMDiffAt h₀ (fun B q ↦ projectiveBlockStructureCandidate P Y d q B)
    (fun _ _ ↦ MarkedAffineSplice.AffineEndRadii.freeze_compatible _ _)
    (projectiveBlockStructureMask d expand) (fun _ _ ↦ projectiveBlockMask_mem_Icc _ _ _) (fun B ↦ ?_) (fun B ↦ ?_)
  · let F (q : ProjectiveBlockStructureSource n m) := (q.1.1, outputHalfPlaneCoordinate d q.2)
    have hF : ContDiffAt ℝ ∞ F p.1 :=
      (contDiff_fst.comp contDiff_fst).contDiffAt.prodMk (contDiffAt_outputHalfPlaneCoordinate
        (d := fun _ : ProjectiveBlockStructureSource n m ↦ d) contDiffAt_const contDiffAt_snd hz)
    obtain ⟨hr,hl,hn⟩ := hGuards B
    exact (projectiveBlockMask_contDiffAt (expand B) (p := F p.1) hr hl hn).comp p.1 hF
  · let F (q : ProjectiveBlockStructureSource n m) := (q.1.2 B,q.2)
    have hC : ContDiff ℝ ∞ (fun q : ProjectiveBlockStructureSource n m ↦ q.1.2 B) :=
      (contDiff_apply ℝ (fun _ : ConsecutiveMarkBlock m ↦ ℝ) B).comp (contDiff_snd.comp contDiff_fst)
    have hF : ContDiffAt ℝ ∞ F p.1 := hC.contDiffAt.prodMk contDiffAt_snd
    have ht := ((centeredReferenceTime_joint_contDiffAt d (p.1.1.2 B) hz (hCenter B)).comp p.1 hF).contMDiffAt
    simpa only [projectiveBlockStructureCandidate, freezeSmooth_endomorphism, Function.comp_def, F] using
      ((blockPairData P Y B).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp p
        ((ht.comp p contMDiffAt_fst).prodMk contMDiffAt_snd))

end JainFirst.NativeInterface.V2

