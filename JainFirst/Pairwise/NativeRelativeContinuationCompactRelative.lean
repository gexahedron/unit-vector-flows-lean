module

public import JainFirst.Pairwise.NativeRelativeContinuationCompactSelected
public import JainFirst.Pairwise.NativeRelativeContinuationWindows
import Mathlib.Tactic.Linarith

/-!
# A smooth relative family at the same selected compact members

The original forward family supplies the same Hilbert parameter directions.
The original selected forward and reverse members are the fixed broken faces.
Their identity face, endpoint collars and boundary structures are retained.
The middle perturbation decays at infinite neck instead of leaving a third
continuation datum.
-/

@[expose] public noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]

variable {A B : StripData (sphereProductForm (Dart E))}

/-- One explicit relative family at exactly the two supplied selected
members, using the original forward family's permitted Hilbert directions. -/
def selectedCompactRelativeData (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : Λ) (T : ℝ) (c : Λ) :
    ContinuationData (sphereProductForm (Dart E)) :=
  relativeData Qf.family (selectedCompactRoundTrip Qf Qr bf br).data T c

theorem selectedCompactRelativeData_identity
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) :
    selectedCompactRelativeData Qf Qr bf br 0 c = ContinuationData.ofStripData A := by
  rw [selectedCompactRelativeData, relativeData_eq_base_of_nonpos _ _ le_rfl]
  exact selectedCompactRoundTrip_identity Qf Qr bf br

theorem selectedCompactRelativeData_parameter_zero
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : Λ) (T : ℝ) :
    selectedCompactRelativeData Qf Qr bf br T 0 =
      (selectedCompactRoundTrip Qf Qr bf br).data T :=
  relativeData_parameter_zero Qf.family _ T

theorem selectedCompactRelativeData_ends
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) {T : ℝ} (hT : 0 ≤ T) :
    (selectedCompactRelativeData Qf Qr bf br T c).ExactOnStripData A (Iic (-T)) ∧
    (selectedCompactRelativeData Qf Qr bf br T c).ExactOnStripData A (Ici (T + 1)) := by
  have h := selectedCompactRoundTrip_ends Qf Qr bf br hT
  constructor
  · exact relativeData_exactOnStripData Qf.family _ T c A (Iic (-T)) h.1
      (fun s hs ↦ Or.inl (by change s ≤ -T at hs; linarith))
  · exact relativeData_exactOnStripData Qf.family _ T c A (Ici (T + 1)) h.2
      (fun s hs ↦ Or.inr (by change T + 1 ≤ s at hs; linarith))

theorem selectedCompactRelativeData_jointSmooth_hamiltonian
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : Λ) :
    ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (fun q : ((ℝ × Λ) × R2) × (Dart E → UnitSphere) ↦
        (selectedCompactRelativeData Qf Qr bf br q.1.1.1 q.1.1.2).hamiltonian (q.1.2, q.2)) :=
  relativeData_jointSmooth_hamiltonian Qf.family _
    (selectedCompactRoundTrip_jointSmooth_hamiltonian Qf Qr bf br)

theorem selectedCompactRelativeData_jointSmooth_structure
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : Λ) :
    ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod (sphereProductModel (Dart E)))
      (((sphereProductModel (Dart E))).prod 𝓘(ℝ, (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        (Dart E → EuclideanSpace ℝ (Fin 2)))) ∞
      (fun q : ((ℝ × Λ) × R2) × (Dart E → UnitSphere) ↦ TotalSpace.mk'
        ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
        (E := fun x : (Dart E → UnitSphere) ↦ TangentSpace (sphereProductModel (Dart E)) x →L[ℝ] TangentSpace (sphereProductModel (Dart E)) x) q.2
        ((selectedCompactRelativeData Qf Qr bf br q.1.1.1 q.1.1.2).complexStructure.tangentEndomorphism
          (q.1.2, q.2))) := by
  have hparam : ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod (sphereProductModel (Dart E))) 𝓘(ℝ, ℝ × Λ) ∞
      (fun q : ((ℝ × Λ) × R2) × (Dart E → UnitSphere) ↦ q.1.1) :=
    contMDiff_fst.fst
  have hT : ContMDiff ((𝓘(ℝ, ℝ × Λ).prod S).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (fun q : ((ℝ × Λ) × R2) × (Dart E → UnitSphere) ↦ q.1.1.1) :=
    contDiff_fst.contMDiff.comp hparam
  exact (selectedCompactRoundTrip_jointSmooth_structure Qf Qr bf br).comp
    ((hT.prodMk contMDiff_fst.snd).prodMk contMDiff_snd)

theorem selectedCompactRelativeData_lower_boundary
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hA : ∀ x, A.complexStructure.tangentEndomorphism (0, x) = J.toEndomorphism x)
    (hB : ∀ x, B.complexStructure.tangentEndomorphism (0, x) = J.toEndomorphism x)
    (T s : ℝ) (x : (Dart E → UnitSphere)) :
    (selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism
      ((s, 0), x) = J.toEndomorphism x :=
  selectedCompactRoundTrip_lower_boundary Qf Qr bf br J hA hB T s x

theorem selectedCompactRelativeData_upper_boundary
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hA : ∀ x, A.complexStructure.tangentEndomorphism (1, x) = J.toEndomorphism x)
    (hB : ∀ x, B.complexStructure.tangentEndomorphism (1, x) = J.toEndomorphism x)
    (T s : ℝ) (x : (Dart E → UnitSphere)) :
    (selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism
      ((s, 1), x) = J.toEndomorphism x :=
  selectedCompactRoundTrip_upper_boundary Qf Qr bf br J hA hB T s x

/-- The extra relative parameter leaves every bounded entering window
literally equal to the original selected forward member at large neck. -/
theorem selectedCompactRelativeData_forward_window
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) (C : ℝ) {T : ℝ} (hT : max 1 (C + 1) ≤ T)
    {s : ℝ} (hs : s ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt (selectedCompactRelativeData Qf Qr bf br T c) (Qf.family.data bf)
      (s - T, t) (s, t) :=
  (relativeData_agreesAt_left_window Qf.family _ c C hT hs t).trans
    (selectedCompactRoundTrip_forward_window Qf Qr bf br C hT hs t)

/-- The extra relative parameter leaves every bounded leaving window
literally equal to the original selected reverse member at large neck. -/
theorem selectedCompactRelativeData_reverse_window
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) (C : ℝ) {T : ℝ} (hT : max 1 (C + 1) ≤ T)
    {s : ℝ} (hs : s ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt (selectedCompactRelativeData Qf Qr bf br T c) (Qr.family.data br)
      (s + T, t) (s, t) :=
  (relativeData_agreesAt_right_window Qf.family _ c C hT hs t).trans
    (selectedCompactRoundTrip_reverse_window Qf Qr bf br C hT hs t)

/-- The central target structure is exactly the original middle structure. -/
theorem selectedCompactRelativeData_middle_structure
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) {T s : ℝ} (hT : 1 ≤ T) (hs : s ∈ Icc (1 - T) T)
    (t : ℝ) (x : (Dart E → UnitSphere)) :
    (selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism
      ((s, t), x) = B.complexStructure.tangentEndomorphism (t, x) :=
  (selectedCompactRoundTrip_middle Qf Qr bf br hT).complexStructure s hs t x

/-- A fixed relative parameter leaves the original middle Hamiltonian in
the central limit. In particular it creates no persistent third datum. -/
theorem selectedCompactRelativeData_middle_hamiltonian_tendsto
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) (s t : ℝ) (x : (Dart E → UnitSphere)) :
    Tendsto (fun T : ℝ ↦
      (selectedCompactRelativeData Qf Qr bf br T c).hamiltonian ((s, t), x))
      atTop (𝓝 (B.hamiltonian (t, x))) := by
  let F := (selectedCompactRoundTrip Qf Qr bf br).data
  have he : (fun T : ℝ ↦ (F T).hamiltonian ((s, t), x)) =ᶠ[atTop]
      fun _ ↦ B.hamiltonian (t, x) := by
    filter_upwards [eventually_ge_atTop (max 1 (max (1 - s) s))] with T hT
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hTm : max (1 - s) s ≤ T := (le_max_right _ _).trans hT
    have hl : 1 - s ≤ T := (le_max_left _ _).trans hTm
    have hr : s ≤ T := (le_max_right _ _).trans hTm
    exact (selectedCompactRoundTrip_middle Qf Qr bf br hT1).hamiltonian s
      ⟨by linarith, hr⟩ t x
  have hb : Tendsto (fun T : ℝ ↦ (F T).hamiltonian ((s, t), x))
      atTop (𝓝 (B.hamiltonian (t, x))) :=
    tendsto_const_nhds.congr' he.symm
  have hd := relativeData_hamiltonian_difference_tendsto_zero Qf.family F c (s, t) x
  simpa only [selectedCompactRelativeData, F, zero_add, sub_add_cancel] using hd.add hb

end JainFirst.Pairwise.NativeRelativeContinuation

