module

public import JainFirst.Pairwise.TrineKleinPerturbations
public import JainFirst.Native.NativeKleinLocalizedFields
public import JainFirst.Native.StripPerturbationWindow
public import JainFirst.Pairwise.TrineKleinFreeness

/-!
# Localized four-companion perturbations on actual trine strips

At a point avoiding the three complete companion slices, the compactified
strip supplies a common time-target window. A native compatible direction
can have any prescribed value there. Its four-companion sum agrees with the
original field on the entire strip, including both chord ends, and vanishes
on the prescribed invariant frozen region.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Time" => ℝ × TrineProduct
local notation "End" => TrineArcFibre →L[ℝ] TrineArcFibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

/-- A prescribed compatible value is realized by a localized native field
whose four-companion sum has precisely the same action along the whole
compactified strip. Complete-slice avoidance is the explicit hypothesis. -/
theorem exists_trineKlein_localizedField
    (u : C(ChordInterval × ChordInterval, TrineProduct))
    (K : Set TrineProduct) (hK : IsClosed K)
    (hKρ : ∀ p, ambientAntipode p ∈ K ↔ p ∈ K)
    (hKP : ∀ p, swapLast p ∈ K ↔ p ∈ K)
    (s t : ChordInterval) (ht : (t : ℝ) ∈ Ioo 0 1) (hpK : u (s, t) ∉ K)
    (hρ : ∀ r : ChordInterval, u (s, t) ≠ ambientAntipode (u (r, t)))
    (hP : ∀ r : ChordInterval, u (s, t) ≠ swapLast (u (r, t)))
    (hρP : ∀ r : ChordInterval, u (s, t) ≠ ambientAntipode (swapLast (u (r, t))))
    (A : EndAt (u (s, t)))
    (hA : A.toLinearMap ∈
      ((hσ).symplecticFormAt (u (s, t))).compatibleTangentSpace ((J₀).almostComplexStructureAt (u (s, t)))) :
    ∃ C : ∀ q : Time, EndAt q.2,
      ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
        (fun q : Time ↦ TotalSpace.mk' End (E := fun p : TrineProduct ↦ EndAt p) q.2 (C q)) ∧
      (∀ q, (C q).toLinearMap ∈
        ((hσ).symplecticFormAt q.2).compatibleTangentSpace ((J₀).almostComplexStructureAt q.2)) ∧
      (∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → C q = 0) ∧
      (∀ q : Time, q.2 ∈ K → trineKleinCayleySum C q = 0) ∧
      trineKleinCayleySum C ((t : ℝ), u (s, t)) = A ∧
      ∀ r q : ChordInterval,
        trineKleinCayleySum C ((q : ℝ), u (r, q)) = C ((q : ℝ), u (r, q)) := by
  let R : C(TrineProduct, TrineProduct) := ⟨ambientAntipode, contMDiff_ambientAntipode.continuous⟩
  let P : C(TrineProduct, TrineProduct) := ⟨swapLast, swapLast.continuous⟩
  let RP := R.comp P
  have hRP : Function.Involutive RP := by
    intro p
    change ambientAntipode (swapLast (ambientAntipode (swapLast p))) = p
    rw [swapLast_ambientAntipode, ambientAntipode_twice, swapLast_twice]
  have hKRP (p : TrineProduct) : RP p ∈ K ↔ p ∈ K :=
    (hKρ (swapLast p)).trans (hKP p)
  obtain ⟨TR, UR, hTR, hUR, htR, hpR, hTRt, hURK, _, _, _, hRa⟩ :=
    exists_paired_compactStrip_window u R ambientAntipode_twice K hK hKρ s t ht hpK hρ
  obtain ⟨TP, UP, hTP, hUP, htP, hpP, _, _, _, _, _, hPa⟩ :=
    exists_paired_compactStrip_window u P swapLast_twice K hK hKP s t ht hpK hP
  obtain ⟨TQ, UQ, hTQ, hUQ, htQ, hpQ, _, _, _, _, _, hQa⟩ :=
    exists_paired_compactStrip_window u RP hRP K hK hKRP s t ht hpK hρP
  let T := TR ∩ TP ∩ TQ
  let U := UR ∩ UP ∩ UQ
  have hT : IsOpen T := (hTR.inter hTP).inter hTQ
  have hU : IsOpen U := (hUR.inter hUP).inter hUQ
  have htT : (t : ℝ) ∈ T := ⟨⟨htR, htP⟩, htQ⟩
  have hpU : u (s, t) ∈ U := ⟨⟨hpR, hpP⟩, hpQ⟩
  have hTt : T ⊆ Ioo (0 : ℝ) 1 := fun _ h ↦ hTRt h.1.1
  have hUK : U ⊆ Kᶜ := fun _ h ↦ hURK h.1.1
  obtain ⟨C, hCs, hCc, hCvalue, hCtime, hCspace⟩ :=
    exists_nativeCompatibleLocalizedField trineProductForm hσ J₀
      triangleProductStructure_compatible.invariant (t : ℝ) (u (s, t)) T U hT htT hU hpU A hA
  have hCoff (q : Time) (hq : q.1 ∉ Icc (0 : ℝ) 1) : C q = 0 :=
    hCtime q (fun h ↦ hq (Ioo_subset_Icc_self (hTt h)))
  have hCfixed (q : Time) (hq : q.2 ∈ K) : C q = 0 :=
    hCspace q (fun h ↦ hUK h hq)
  have hFrozen (q : Time) (hq : q.2 ∈ K) : trineKleinCayleySum C q = 0 := by
    apply nativeKleinSum_zero_on_invariant ambientAntipodeDiffeomorph swapLast
      (univ ×ˢ K) (fun q h ↦ ⟨mem_univ _, (hKρ q.2).mpr h.2⟩)
      (fun q h ↦ ⟨mem_univ _, (hKP q.2).mpr h.2⟩) C
      (fun q h ↦ hCfixed q h.2) q ⟨mem_univ _, hq⟩
  have hAlong (r q : ChordInterval) :
      trineKleinCayleySum C ((q : ℝ), u (r, q)) = C ((q : ℝ), u (r, q)) := by
    apply nativeKleinSum_eq_of_companion_zero ambientAntipodeDiffeomorph swapLast C
      ((q : ℝ), u (r, q))
    · by_cases hq : (q : ℝ) ∈ T
      · exact hCspace _ (fun h ↦ (hRa q hq.1.1 r).1 h.1.1)
      · exact hCtime _ hq
    · by_cases hq : (q : ℝ) ∈ T
      · exact hCspace _ (fun h ↦ (hPa q hq.1.2 r).1 h.1.2)
      · exact hCtime _ hq
    · by_cases hq : (q : ℝ) ∈ T
      · exact hCspace _ (fun h ↦ (hQa q hq.2 r).1 h.2)
      · exact hCtime _ hq
  exact ⟨C, hCs, hCc, hCoff, hFrozen, (hAlong s t).trans hCvalue, hAlong⟩

/-- The localized four-companion construction is realized by actual
compatible height data. Every member has the original Hamiltonian and both
symmetries; the round structure is fixed on `K`. Its normalized derivative
along the complete strip is the derivative of the original local field. -/
theorem exists_trineKlein_localizedPerturbation
    (ε : ℝ) (u : C(ChordInterval × ChordInterval, TrineProduct))
    (K : Set TrineProduct) (hK : IsClosed K)
    (hKρ : ∀ p, ambientAntipode p ∈ K ↔ p ∈ K)
    (hKP : ∀ p, swapLast p ∈ K ↔ p ∈ K)
    (s t : ChordInterval) (ht : (t : ℝ) ∈ Ioo 0 1) (hpK : u (s, t) ∉ K)
    (hρ : ∀ r : ChordInterval, u (s, t) ≠ ambientAntipode (u (r, t)))
    (hP : ∀ r : ChordInterval, u (s, t) ≠ swapLast (u (r, t)))
    (hρP : ∀ r : ChordInterval, u (s, t) ≠ ambientAntipode (swapLast (u (r, t))))
    (A : EndAt (u (s, t)))
    (hA : A.toLinearMap ∈
      ((hσ).symplecticFormAt (u (s, t))).compatibleTangentSpace ((J₀).almostComplexStructureAt (u (s, t)))) :
    ∃ C : ∀ q : Time, EndAt q.2, ∃ P : TrineKleinPerturbation (heightData ε) 0 C,
      trineKleinCayleySum C ((t : ℝ), u (s, t)) = A ∧
      (∀ (b : ℝ) (q : Time), q.2 ∈ K →
        (P.data b).complexStructure.tangentEndomorphism q = (J₀).toEndomorphism q.2) ∧
      ∀ r q : ChordInterval,
        fderiv ℝ (fun b ↦ (show End from (P.data b).complexStructure.tangentEndomorphism
          ((q : ℝ), u (r, q)))) 0 P.direction =
          fderiv ℝ (compatibleCayleyFormula (show End from (J₀).toEndomorphism (u (r, q)))) 0
            (C ((q : ℝ), u (r, q))) := by
  obtain ⟨C, hCs, hCc, hCoff, hFrozen, hValue, hAlong⟩ :=
    exists_trineKlein_localizedField u K hK hKρ hKP s t ht hpK hρ hP hρP A hA
  obtain ⟨P⟩ := exists_heightDataKleinPerturbation ε C hCc hCs hCoff
  refine ⟨C, P, hValue, ?_, ?_⟩
  · intro b q hq
    rw [P.frozen b q (hFrozen q hq)]
    ext v
    exact heightData_structure ε q.1 q.2 v
  · intro r q
    simpa only [Pi.zero_apply, hAlong r q] using (P.derivative ((q : ℝ), u (r, q))).2

end JainFirst.Pairwise.TrineAmbient
