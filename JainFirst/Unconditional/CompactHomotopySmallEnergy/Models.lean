module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSourceReading
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative

/-!
# Compact families of local continuation data

On bounded necks, keep the full interpolation with the original relative
direction. In the middle of a long neck, only its scalar amplitude varies.
The fixed data on the left and right are handled by constant families.
-/

@[expose] public noncomputable section

open Bundle Filter Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CompactHomotopySmallEnergy

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => (sphereProductForm (Dart E))

variable {A B : StripData (sphereProductForm (Dart E))}
variable (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)

/-- The relative direction is fixed while the geometric neck varies. -/
theorem selectedCompactRelativeData_fixedDirection_jointSmooth :
    ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦
        (selectedCompactRelativeData Qf Qr bf br q.1.1 c).hamiltonian
          (q.1.2,q.2)) := by
  have hT : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ q.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have hz : ContMDiff ((𝓘(ℝ).prod S).prod I) S ∞
      (fun q : (ℝ × R2) × M ↦ q.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hc : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ, Λ) ∞
      (fun _ : (ℝ × R2) × M ↦ c) := contMDiff_const
  have hTc : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ, ℝ × Λ) ∞
      (fun q : (ℝ × R2) × M ↦ (q.1.1,c)) := hT.prodMk_space hc
  have hsource : ContMDiff ((𝓘(ℝ).prod S).prod I)
      (𝓘(ℝ, ℝ × Λ).prod S) ∞
      (fun q : (ℝ × R2) × M ↦ ((q.1.1,c),q.1.2)) := hTc.prodMk hz
  have hfull : ContMDiff ((𝓘(ℝ).prod S).prod I)
      ((𝓘(ℝ, ℝ × Λ).prod S).prod I) ∞
      (fun q : (ℝ × R2) × M ↦ (((q.1.1,c),q.1.2),q.2)) :=
    hsource.prodMk contMDiff_snd
  have h := (selectedCompactRelativeData_jointSmooth_hamiltonian Qf Qr bf br).comp hfull
  exact h

/-- A smooth family whose frozen data are the prescribed round trips. -/
def neckFamily : SmoothFamily form where
  hamiltonian := ⟨fun q ↦
    (selectedCompactRelativeData Qf Qr bf br q.1.1 c).hamiltonian (q.1.2,q.2),
    selectedCompactRelativeData_fixedDirection_jointSmooth Qf Qr bf br c⟩
  complexStructure := (selectedCompactRoundTrip Qf Qr bf br).complexStructure
  tame := (selectedCompactRoundTrip Qf Qr bf br).tame
  invariant := (selectedCompactRoundTrip Qf Qr bf br).invariant

theorem neckFamily_data (T : ℝ) :
    (neckFamily Qf Qr bf br c).data T =
      selectedCompactRelativeData Qf Qr bf br T c := by
  apply data_eq_of_agreesAt
  intro z
  exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

/-- Only the perturbation amplitude varies in this family. -/
def middleFamily : SmoothFamily form where
  hamiltonian := ⟨fun q ↦
    (ContinuationData.ofStripData B).hamiltonian (q.1.2,q.2) -
      q.1.1 * Qf.family.perturbation c (q.1.2,q.2), by
    have hq : ContMDiff ((𝓘(ℝ).prod S).prod I) ((S).prod I) ∞
        (fun q : (ℝ × R2) × M ↦ (q.1.2,q.2)) :=
      contMDiff_fst.snd.prodMk contMDiff_snd
    exact ((ContinuationData.ofStripData B).hamiltonian.contMDiff.comp hq).sub
      ((contMDiff_fst.comp contMDiff_fst).mul
        ((Qf.family.perturbation c).contMDiff.comp hq))⟩
  complexStructure := (SmoothFamily.constant (ContinuationData.ofStripData B)).complexStructure
  tame := (SmoothFamily.constant (ContinuationData.ofStripData B)).tame
  invariant := (SmoothFamily.constant (ContinuationData.ofStripData B)).invariant

theorem middleFamily_agrees {T : ℝ} (hT : 1 ≤ T) {s : ℝ}
    (hs : s ∈ Icc (1-T) T) (t : ℝ) :
    AgreesAt (selectedCompactRelativeData Qf Qr bf br T c)
      ((middleFamily Qf c).data (relativeScale T)) (s,t) (s,t) := by
  have h := agreesAt_of_exact (selectedCompactRoundTrip_middle Qf Qr bf br hT) hs s t
  refine ⟨?_,fun x ↦ (h.2 x).trans
    ((SmoothFamily.constant_agrees (ContinuationData.ofStripData B) (relativeScale T)
      (s,t)).2 x).symm⟩
  intro x
  rw [selectedCompactRelativeData,relativeData_hamiltonian,h.1 x]
  rfl

end JainFirst.Unconditional.CompactHomotopySmallEnergy
