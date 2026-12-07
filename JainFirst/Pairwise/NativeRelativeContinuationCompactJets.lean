module

public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
public import JainFirst.Pairwise.NativeRelativeContinuationJets
import Mathlib.Tactic.Linarith

/-!
# The actual compact middle datum is the full smooth central limit

For every fixed relative parameter, the actual Hamiltonian converges to the
original middle Hamiltonian in every local C^n seminorm on compact coordinate
sets. The selected baseline is exactly the middle datum on a neighbourhood
of those sets at large neck, so equality of values is not used as a substitute
for equality of derivative germs. The whole complex structure is locally
identical to the middle structure, giving identical jets in every readout.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Floer JainFirst.Analysis
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]

variable {A B : StripData (sphereProductForm (Dart E))}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [Fintype E] [NormedSpace ℝ X] in
/-- A fixed compact coordinate set lies strictly inside the middle source
slab at one common later neck. Continuity then gives a neighbourhood at each
point, as required for equality of all derivative germs. -/
private theorem compact_middle_source_germs
    (φ : X → R2 × (Dart E → UnitSphere)) {C : Set X} (hC : IsCompact C)
    (hφ : ∀ w ∈ C, ContinuousAt φ w) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ ∀ w ∈ C,
      ∀ᶠ v in 𝓝 w, (φ v).1.1 ∈ Icc (1 - T) T := by
  have hc : ContinuousOn (fun w ↦ (φ w).1.1) C :=
    fun w hw ↦ ((hφ w hw).fst.fst).continuousWithinAt
  obtain ⟨Bbound, hBbound⟩ := hC.exists_bound_of_continuousOn hc
  filter_upwards [eventually_ge_atTop (max 1 (Bbound + 2))] with T hT
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTB : Bbound + 2 ≤ T := (le_max_right _ _).trans hT
  refine ⟨hT1, fun w hw ↦ ?_⟩
  have hb : |(φ w).1.1| ≤ Bbound := by
    simpa only [Real.norm_eq_abs] using hBbound w hw
  have hl := (abs_le.mp hb).1
  have hr := (abs_le.mp hb).2
  have hm : (φ w).1.1 ∈ Ioo (1 - T) T := ⟨by linarith, by linarith⟩
  exact (((hφ w hw).fst.fst).eventually (isOpen_Ioo.mem_nhds hm)).mono
    (fun _ hv ↦ ⟨hv.1.le, hv.2.le⟩)

omit [NormedSpace ℝ X] in
/-- The selected baseline is the original middle Hamiltonian as a local
germ, uniformly after one neck for each compact coordinate set. -/
theorem selectedCompactRoundTrip_middle_hamiltonian_germs
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : Λ) (φ : X → R2 × (Dart E → UnitSphere)) {C : Set X} (hC : IsCompact C)
    (hφ : ∀ w ∈ C, ContinuousAt φ w) :
    ∀ᶠ T : ℝ in atTop, ∀ w ∈ C,
      (fun v ↦ ((selectedCompactRoundTrip Qf Qr bf br).data T).hamiltonian (φ v))
        =ᶠ[𝓝 w] (fun v ↦ (ContinuationData.ofStripData B).hamiltonian (φ v)) := by
  filter_upwards [compact_middle_source_germs φ hC hφ] with T hT
  intro w hw
  filter_upwards [hT.2 w hw] with v hv
  exact (selectedCompactRoundTrip_middle Qf Qr bf br hT.1).hamiltonian
    (φ v).1.1 hv (φ v).1.2 (φ v).2

/-- At fixed original relative parameter the actual middle Hamiltonian
converges to the SAME original B in every local C^n seminorm. -/
theorem selectedCompactRelativeData_uniform_middle_jets
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) (φ : X → R2 × (Dart E → UnitSphere)) {C : Set X} (hC : IsCompact C)
    (hφ : ∀ w ∈ C, ContMDiffAt 𝓘(ℝ, X) ((S).prod (sphereProductModel (Dart E))) ∞ φ w) (n : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ w ∈ C,
      ‖iteratedFDeriv ℝ n
        (fun v ↦ (selectedCompactRelativeData Qf Qr bf br T c).hamiltonian (φ v) -
          (ContinuationData.ofStripData B).hamiltonian (φ v)) w‖ < ε := by
  intro ε hε
  have hsmall := relativeData_uniform_iteratedFDeriv_difference Qf.family
    (selectedCompactRoundTrip Qf Qr bf br).data c φ hC hφ n ε hε
  have hmiddle := selectedCompactRoundTrip_middle_hamiltonian_germs
    Qf Qr bf br φ hC (fun w hw ↦ (hφ w hw).continuousAt)
  filter_upwards [hsmall, hmiddle] with T hsmallT hmiddleT
  intro w hw
  have heq :
      (fun v ↦ (selectedCompactRelativeData Qf Qr bf br T c).hamiltonian (φ v) -
        (ContinuationData.ofStripData B).hamiltonian (φ v))
        =ᶠ[𝓝 w]
      (fun v ↦ (relativeData Qf.family (selectedCompactRoundTrip Qf Qr bf br).data T c).hamiltonian
          (φ v) -
        ((selectedCompactRoundTrip Qf Qr bf br).data T).hamiltonian (φ v)) := by
    filter_upwards [hmiddleT w hw] with v hv
    rw [hv]
    rfl
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hsmallT w hw

/-- The actual central structure has exactly the original B jets in every
target-bundle readout. Local equality makes this independent of how that
readout is extended outside its chart. -/
theorem selectedCompactRelativeData_middle_structure_jets
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) (φ : X → R2 × (Dart E → UnitSphere)) {C : Set X} (hC : IsCompact C)
    (hφ : ∀ w ∈ C, ContinuousAt φ w)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (read : (q : R2 × (Dart E → UnitSphere)) → (TangentSpace (sphereProductModel (Dart E)) q.2 →L[ℝ] TangentSpace (sphereProductModel (Dart E)) q.2) → Y)
    (n : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ w ∈ C,
      iteratedFDeriv ℝ n
        (fun v ↦ read (φ v)
          ((selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism
            (φ v))) w =
      iteratedFDeriv ℝ n
        (fun v ↦ read (φ v)
          ((ContinuationData.ofStripData B).complexStructure.tangentEndomorphism (φ v))) w := by
  filter_upwards [compact_middle_source_germs φ hC hφ] with T hT
  intro w hw
  have heq :
      (fun v ↦ read (φ v)
        ((selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism (φ v)))
        =ᶠ[𝓝 w]
      (fun v ↦ read (φ v)
        ((ContinuationData.ofStripData B).complexStructure.tangentEndomorphism (φ v))) := by
    filter_upwards [hT.2 w hw] with v hv
    have hJ := selectedCompactRelativeData_middle_structure Qf Qr bf br c hT.1 hv
      (φ v).1.2 (φ v).2
    exact congrArg (read (φ v))
      (hJ.trans (ofStripData_structure B (φ v).1 (φ v).2).symm)
  exact (heq.iteratedFDeriv ℝ n).eq_of_nhds

end JainFirst.Pairwise.NativeRelativeContinuation

