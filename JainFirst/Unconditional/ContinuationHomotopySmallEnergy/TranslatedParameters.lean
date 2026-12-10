module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationCompactCore
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Compact parameter ranges for the original translated homotopy

The relative direction is fixed.  Each long-neck window is an original
one-way member at `b + relativeScale T • c`, in the compact affine segment
between `b` and `b + c`.  It is not the selected member at `b` at a finite
neck.  The literal data and both selected parameters are retained.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

/-- The fixed affine segment of original Hilbert parameters. -/
def affineParameter (b c : Λ) (a : ℝ) : Λ := b + a • c

theorem contDiff_affineParameter (b c : Λ) :
    ContDiff ℝ ∞ (affineParameter b c) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem isCompact_affineParameter_segment (b c : Λ) :
    IsCompact (affineParameter b c '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image (contDiff_affineParameter b c).continuous

theorem relativeScale_mem_parameterInterval {T : ℝ} (hT : 0 ≤ T) :
    relativeScale T ∈ Icc (0 : ℝ) 1 :=
  ⟨relativeScale_nonneg T, relativeScale_le_one hT⟩

/-- The actual relative parameter lies in one compact segment fixed before
all neck lengths, without a new choice of continuation member. -/
theorem shiftedParameter_mem_compact_segment (b c : Λ) {T : ℝ} (hT : 0 ≤ T) :
    shiftedParameter b T c ∈ affineParameter b c '' Icc (0 : ℝ) 1 :=
  ⟨relativeScale T, relativeScale_mem_parameterInterval hT, rfl⟩

section Family

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

/-- A real-parameter family of the original members on a fixed affine line.
No boundary condition or complex structure is replaced. -/
def affineMember
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (b c : Λ) (a : ℝ) : ContinuationData form :=
  F.data (affineParameter b c a)

theorem affineMember_sameComplexStructure
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (b c : Λ) (a : ℝ) :
    (affineMember F b c a).complexStructure = D₀.complexStructure :=
  F.sameComplexStructure _

/-- Joint smoothness in the compact real parameter, the original source
coordinates and the original target follows from the same admissible family. -/
theorem affineMember_jointSmooth_hamiltonian
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (b c : Λ) :
    ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦
        (affineMember F b c q.1.1).hamiltonian (q.1.2, q.2)) := by
  have ha : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ q.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have hp := (contDiff_affineParameter b c).contMDiff.comp ha
  have hz : ContMDiff ((𝓘(ℝ).prod S).prod I) S ∞
      (fun q : (ℝ × R2) × M ↦ q.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  exact F.jointSmooth_hamiltonian.comp
    ((hp.prodMk hz).prodMk contMDiff_snd)

end Family

section Moving

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kfirst Ksecond : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bfirst bsecond : Λ) (c : Λ × Λ)

/-- Exact left-window data at every finite long neck.  The compact-family
parameter is the actual relative multiplier; it has not been set to zero. -/
theorem translatedData_left_affineMember {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ T)
    (t : ℝ) :
    AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
      (affineMember Kfirst bfirst c.1 (relativeScale T)) (s,t) (s+T,t) := by
  constructor
  · intro x
    exact data_hamiltonian_left Kfirst Ksecond
      (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2) hT hs t x
  · intro x
    exact data_structure_member Kfirst Ksecond Kfirst
      (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2)
      (affineParameter bfirst c.1 (relativeScale T)) T s (s+T) t x

/-- Exact right-window data at every finite long neck, retaining the
same independently supplied second member and relative direction. -/
theorem translatedData_right_affineMember {T s : ℝ} (hT : 1 ≤ T) (hs : 1-T ≤ s)
    (t : ℝ) :
    AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
      (affineMember Ksecond bsecond c.2 (relativeScale T)) (s,t) (s-T,t) := by
  constructor
  · intro x
    exact data_hamiltonian_right Kfirst Ksecond
      (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2) hT hs t x
  · intro x
    exact data_structure_member Kfirst Ksecond Ksecond
      (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2)
      (affineParameter bsecond c.2 (relativeScale T)) T s (s-T) t x

end Moving

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
