module

public import JainFirst.Unconditional.CompactCompositionFrames.Agreement

/-! The bounded coefficient readout has the exact selected perturbation and structure on the whole target. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeSelectedContinuationSection

variable {E : Type} [Fintype E]
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Amb" => (Dart E → Vec3)
local notation "ωD" => sphereProductForm (Dart E)

variable (R : RoundTrip E)

theorem coefficientLength_core {T : ℝ} (hT : 4 ≤ T) (s : ℝ) :
    coefficientLength T s = s ∨
      (s ∉ Icc (1/4 : ℝ) (3/4) ∧ coefficientLength T s ∉ Icc (1/4 : ℝ) (3/4)) := by
  by_cases hl : s ≤ -2
  · right
    rw [coefficientLength_left hT hl]
    constructor <;> intro hh <;> linarith [hh.1,(clip_bounds (s+T)).2]
  by_cases hr : 2 ≤ s
  · right
    rw [coefficientLength_right hT hr]
    constructor <;> intro hh <;> linarith [hh.2,(clip_bounds (s-T)).1]
  rw [coefficientLength_middle hT (show s ∈ Icc (-2 : ℝ) 2 from ⟨by linarith, by linarith⟩)]
  by_cases hm : s ∈ Icc (-1 : ℝ) 1
  · exact Or.inl (continuationBoundedLength_eq_of_mem hm)
  right
  rcases le_total s 0 with hs|hs
  · have hs' : s ≤ -1 := by by_contra! h; exact hm ⟨h.le,by linarith⟩
    constructor <;> intro hh <;> linarith [hh.1,continuationBoundedLength_le_left zero_le_one hs']
  · have hs' : 1 ≤ s := by by_contra! h; exact hm ⟨by linarith,h.le⟩
    constructor <;> intro hh <;> linarith [hh.2,le_continuationBoundedLength_right zero_le_one hs']

theorem perturbation_agrees {T : ℝ} (hT : 4 ≤ T) (s t : ℝ) (x : Mₛ) :
    R.forward.family.perturbation R.c ((coefficientLength T s,t),x) =
      R.forward.family.perturbation R.c ((s,t),x) := by
  rcases coefficientLength_core hT s with h|⟨hs,hw⟩
  · rw [h]
  have h (u : ℝ) (hu : u ∉ Icc (1/4 : ℝ) (3/4)) :
      R.forward.family.perturbation R.c ((u,t),x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport (fun hz ↦ ?_)
    have h' := (R.forward.family.tsupport_perturbation_subset R.c hz).1
    rw [real_closure_sourceCore_eq] at h'
    exact hu h'.1
  rw [h _ hw,h _ hs]

def clockParameter (r : ℝ) : ℝ × HilbertParameters :=
  (4,(r / relativeScale 4) • R.c)

def equation (q : ℝ × HilbertParameters) : ContinuationData ωD :=
  selectedCompactRelativeData R.forward R.reverse R.bf R.br q.1 q.2

/-- Only the arguments of the two coefficient functions are changed.
The right hand side is the original full equation at the actual neck. -/
theorem exact_coefficients {T : ℝ} (hT : 4 ≤ T) (s t : ℝ) :
    AgreesAt (equation R (clockParameter R (relativeScale T))) (R.datum T)
      (coefficientLength T s,t) (s,t) := by
  have he := fixed_length_base R hT s t
  refine ⟨fun x ↦ ?_,he.2⟩
  change (relativeData R.forward.family ((selectedCompactRoundTrip R.forward R.reverse R.bf R.br).data) 4 ((relativeScale T / relativeScale 4) • R.c)).hamiltonian
    ((coefficientLength T s,t),x) = (relativeData R.forward.family ((selectedCompactRoundTrip R.forward R.reverse R.bf R.br).data) T R.c).hamiltonian ((s,t),x)
  rw [relativeData_hamiltonian,relativeData_hamiltonian,he.1 x,
    R.forward.family.perturbation_smul,perturbation_agrees R hT]
  have h4 : 0 < relativeScale 4 := relativeScale_pos (by norm_num)
  field_simp

end JainFirst.Unconditional.CompactCompositionFrames
