module

public import JainFirst.Pairwise.NativeRelativeContinuationDensity
public import JainFirst.Pairwise.NativeRelativeContinuationCompactCore
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeSupport
public import JainFirst.Floer.CompactStripShift
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Ring
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# Dense original Hamiltonian directions on translated source cores

Source translation uses the existing continuous compactified strip shift,
which fixes both complete end paths. The original scalar family, actual
complex structure, physical map and continuous frame are retained. The test
map, open domain and frame are explicitly reparametrized to use the original
density theorem, then read back in the physical source coordinates.

These are direction-density statements. They do not select a regular
parameter or assume any zero-section or Fredholm conclusion.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The real-coordinate readback of a complex longitudinal translation. -/
theorem realProd_add_real (a : ℝ) (z : ℂ) :
    ρ (z + (a : ℂ)) = ((ρ z).1 + a, (ρ z).2) := by
  change ((z + (a : ℂ)).re, (z + (a : ℂ)).im) = (z.re + a, z.im)
  simp

/-- The compactified source shift has the literal original physical map. -/
theorem stripMap_compactStripShift_complex (a : ℝ)
    (u : C(ChordInterval × ChordInterval, M)) (z : ℂ) :
    stripMap (compactStripShift a u) (ρ z) = stripMap u (ρ (z + (a : ℂ))) := by
  rw [stripMap_compactStripShift, realProd_add_real]

/-- Reparametrize the whole actual datum by the same source translation. -/
def sourceTranslatedData (D : ContinuationData form) (a : ℝ) : ContinuationData form :=
  (SmoothFamily.translated D a).data 1

theorem sourceTranslatedData_structure (D : ContinuationData form)
    (a : ℝ) (z : R2) (x : M) :
    (sourceTranslatedData D a).complexStructure.tangentEndomorphism (z, x) =
      D.complexStructure.tangentEndomorphism ((z.1 + a, z.2), x) := by
  have h : AgreesAt ((SmoothFamily.translated D a).data 1) D z (z.1 + a, z.2) := by
    simpa only [mul_one] using SmoothFamily.translated_agrees D a 1 z
  exact h.2 x

/-- Source translation does not alter the target derivative of a Hamiltonian. -/
theorem sourceTranslatedData_direction (D : ContinuationData form) (a : ℝ)
    (u : C(ChordInterval × ChordInterval, M)) (K : ContinuationHamiltonian I M)
    (z : R2) :
    continuationHamiltonianDirection (sourceTranslatedData D a)
        (compactStripShift a u) K z =
      continuationHamiltonianDirection D u (shiftHamiltonian K (-a)) (z.1 + a, z.2) := by
  unfold continuationHamiltonianDirection
  rw [sourceTranslatedData_structure, stripMap_compactStripShift]
  simp only [shiftHamiltonian_apply, add_neg_cancel_right]

/-- The source reparametrization is a homeomorphism of the full
source-target space, so it preserves compact support. -/
def hamiltonianSourceShift (a : ℝ) : (R2 × M) ≃ₜ (R2 × M) :=
  (Homeomorph.addRight (a, (0 : ℝ))).prodCongr (Homeomorph.refl M)

omit [IsManifold I ∞ M] in
theorem shiftHamiltonian_eq_comp (K : ContinuationHamiltonian I M) (a : ℝ) :
    (shiftHamiltonian K a : R2 × M → ℝ) = K ∘ hamiltonianSourceShift (M := M) a := by
  funext q
  rcases q with ⟨⟨s, t⟩, x⟩
  change K ((s + a, t), x) = K ((s + a, t + 0), x)
  rw [add_zero]

omit [IsManifold I ∞ M] in
theorem shiftHamiltonian_hasCompactSupport (K : ContinuationHamiltonian I M)
    (hK : HasCompactSupport (K : R2 × M → ℝ)) (a : ℝ) :
    HasCompactSupport (shiftHamiltonian K a : R2 × M → ℝ) := by
  rw [shiftHamiltonian_eq_comp]
  exact hK.comp_homeomorph _

omit [IsManifold I ∞ M] in
theorem shiftHamiltonian_shift_neg (K : ContinuationHamiltonian I M) (a : ℝ) :
    shiftHamiltonian (shiftHamiltonian K a) (-a) = K := by
  ext q
  rcases q with ⟨⟨s, t⟩, x⟩
  simp only [shiftHamiltonian_apply, neg_add_cancel_right]

/-- Translate the original open domain with the same physical coordinates. -/
def sourceTranslatedOpen (a : ℝ) (Ω : Opens ℂ) : Opens ℂ :=
  ⟨(fun z : ℂ ↦ z + (a : ℂ)) ⁻¹' (Ω : Set ℂ),
    Ω.isOpen.preimage (continuous_id.add continuous_const)⟩

/-- The original physical frame expressed in the translated source. -/
def sourceTranslatedFrame {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (z : ℂ) : TangentSpace I (stripMap (compactStripShift a u) (ρ z)) ≃L[ℝ] V :=
  frame (z + (a : ℂ))

/-- The original continuity premise is retained under the explicit source
translation; no extra continuous-frame hypothesis is introduced. -/
theorem sourceTranslatedFrame_continuousOn
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) {Ω : Opens ℂ} (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    (v : (z : ℂ) → TangentSpace I (stripMap (compactStripShift a u) (ρ z)))
    (hv : ContinuousOn
      (fun z ↦ (⟨stripMap (compactStripShift a u) (ρ z), v z⟩ : TangentBundle I M))
      (sourceTranslatedOpen a Ω)) :
    ContinuousOn (fun z ↦ sourceTranslatedFrame a u frame z (v z))
      (sourceTranslatedOpen a Ω) := by
  let vp : (z : ℂ) → TangentSpace I (stripMap u (ρ z)) := fun z ↦ v (z - (a : ℂ))
  have hvp : ContinuousOn
      (fun z ↦ (⟨stripMap u (ρ z), vp z⟩ : TangentBundle I M)) Ω := by
    have hc := hv.comp (continuous_id.sub continuous_const).continuousOn
      (show MapsTo (fun z : ℂ ↦ z - (a : ℂ)) (Ω : Set ℂ) (sourceTranslatedOpen a Ω) from
        fun z hz ↦ by
          change z - (a : ℂ) + (a : ℂ) ∈ (Ω : Set ℂ)
          simpa only [sub_add_cancel] using hz)
    refine hc.congr ?_
    intro z _
    change (⟨stripMap u (ρ z), v (z - (a : ℂ))⟩ : TangentBundle I M) =
      (⟨stripMap (compactStripShift a u) (ρ (z - (a : ℂ))), v (z - (a : ℂ))⟩ :
        TangentBundle I M)
    have hmap : stripMap (compactStripShift a u) (ρ (z - (a : ℂ))) =
        stripMap u (ρ z) := by
      rw [stripMap_compactStripShift_complex, sub_add_cancel]
    exact congrArg (fun x : M ↦ (⟨x, v (z - (a : ℂ))⟩ : TangentBundle I M)) hmap.symm
  have hf := (hframe vp hvp).comp (continuous_id.add continuous_const).continuousOn
    (show MapsTo (fun z : ℂ ↦ z + (a : ℂ)) (sourceTranslatedOpen a Ω) (Ω : Set ℂ) from
      fun _ hz ↦ hz)
  refine hf.congr ?_
  intro z _
  change frame (z + (a : ℂ)) (v z) =
    frame (z + (a : ℂ)) (v (z + (a : ℂ) - (a : ℂ)))
  exact congrArg (fun w : ℂ ↦ frame (z + (a : ℂ)) (v w))
    (add_sub_cancel_right z (a : ℂ)).symm

theorem sourceTranslatedFrame_direction
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : ContinuationData form) (a : ℝ) (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (K : ContinuationHamiltonian I M) (z : ℂ) :
    sourceTranslatedFrame a u frame z
        (continuationHamiltonianDirection (sourceTranslatedData D a)
          (compactStripShift a u) K (ρ z)) =
      frame (z + (a : ℂ))
        (continuationHamiltonianDirection D u (shiftHamiltonian K (-a))
          (ρ (z + (a : ℂ)))) := by
  change frame (z + (a : ℂ)) _ = _
  rw [sourceTranslatedData_direction, realProd_add_real]

omit [IsManifold I ∞ M] in
/-- The whole topological support of a physical localized Hamiltonian is
translated back to the original source core. -/
theorem shiftHamiltonian_localized_support
    (K : ContinuationHamiltonian I M) (a : ℝ) {W : Set ℂ}
    (hK : tsupport (K : R2 × M → ℝ) ⊆ (ρ '' W) ×ˢ univ) :
    tsupport (shiftHamiltonian K a : R2 × M → ℝ) ⊆
      (ρ '' ((fun z : ℂ ↦ z + (a : ℂ)) ⁻¹' W)) ×ˢ univ := by
  rw [shiftHamiltonian_eq_comp, tsupport_comp_eq_preimage]
  rintro ⟨⟨s, t⟩, x⟩ hq
  have h := hK hq
  rcases h.1 with ⟨z, hz, heq⟩
  change (z.re, z.im) = (s + a, t + 0) at heq
  refine ⟨⟨z - (a : ℂ), ?_, ?_⟩, mem_univ _⟩
  · simpa only [mem_preimage, sub_add_cancel] using hz
  · change ((z - (a : ℂ)).re, (z - (a : ℂ)).im) = (s, t)
    have hre := congrArg Prod.fst heq
    have him := congrArg Prod.snd heq
    simp only [add_zero] at hre him
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    exact Prod.ext (by rw [hre, add_sub_cancel_right]) him

variable {D₀ : ContinuationData form} {P_minus P_plus : StripData form}
  {O_target K_target : Set M}
  (Q : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)

/-- Dense original directions in actual physical coordinates on a translated
free core, for an arbitrary original continuous compactified map. -/
theorem sourceTranslated_dense_directions (D : ContinuationData form) (a : ℝ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens ℂ} (hΩ : ∀ z ∈ closure sourceCore, z + (a : ℂ) ∈ Ω)
    {W : Set ℂ} (hW : IsOpen W)
    (hWcore : ∀ z ∈ W, z - (a : ℂ) ∈ sourceCore)
    (u : C(ChordInterval × ChordInterval, M))
    (hU : ∀ z ∈ W, stripMap u (ρ z) ∈ O_target)
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    (K : ContinuationHamiltonian I M)
    (hK : HasCompactSupport (K : R2 × M → ℝ))
    (hKW : tsupport (K : R2 × M → ℝ) ⊆ (ρ '' W) ×ˢ univ) :
    ∃ b : ℕ → Λ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ (Ω : Set ℂ),
      ‖frame z (continuationHamiltonianDirection D u
          (shiftHamiltonian (Q.perturbation (b n)) (-a)) (ρ z)) -
        frame z (continuationHamiltonianDirection D u K (ρ z))‖ < ε := by
  let W₀ : Set ℂ := (fun z : ℂ ↦ z + (a : ℂ)) ⁻¹' W
  have hW₀ : IsOpen W₀ := hW.preimage (continuous_id.add continuous_const)
  have hW₀core : W₀ ⊆ sourceCore := by
    intro z hz
    simpa only [add_sub_cancel_right] using hWcore (z + (a : ℂ)) hz
  have hU₀ : ∀ z ∈ W₀,
      stripMap (compactStripShift a u) (ρ z) ∈ O_target := by
    intro z hz
    rw [stripMap_compactStripShift_complex]
    exact hU _ hz
  obtain ⟨b, hb⟩ := dense_directions_at_data Q (sourceTranslatedData D a)
    (Ω := sourceTranslatedOpen a Ω) hΩ hW₀ hW₀core (compactStripShift a u) hU₀
    (sourceTranslatedFrame a u frame) (sourceTranslatedFrame_continuousOn a u frame hframe)
    (shiftHamiltonian K a) (shiftHamiltonian_hasCompactSupport K hK a)
    (shiftHamiltonian_localized_support K a hKW)
  refine ⟨b, fun ε hε ↦ ?_⟩
  filter_upwards [hb ε hε] with n hn
  intro z hz
  have hz' : z - (a : ℂ) ∈ sourceTranslatedOpen a Ω := by
    change z - (a : ℂ) + (a : ℂ) ∈ (Ω : Set ℂ)
    change z ∈ (Ω : Set ℂ) at hz
    simpa only [sub_add_cancel] using hz
  have h := hn (z - (a : ℂ)) hz'
  simp only [sourceTranslatedFrame_direction, shiftHamiltonian_shift_neg] at h
  exact (sub_add_cancel z (a : ℂ)) ▸ h

/-- The original frame estimate also transfers to each translated source
core. Its constant may depend on the fixed neck, actual datum and frame. -/
theorem sourceTranslated_frame_direction_bound (D : ContinuationData form) (a : ℝ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens ℂ} (hΩ : ∀ z ∈ closure sourceCore, z + (a : ℂ) ∈ Ω)
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Λ) (z : ℂ), z ∈ Ω →
      ‖frame z (continuationHamiltonianDirection D u
        (shiftHamiltonian (Q.perturbation b) (-a)) (ρ z))‖ ≤ C * ‖b‖ := by
  obtain ⟨C, hC, hb⟩ := frame_direction_bound_at_data Q (sourceTranslatedData D a)
    (Ω := sourceTranslatedOpen a Ω) hΩ (compactStripShift a u)
    (sourceTranslatedFrame a u frame) (sourceTranslatedFrame_continuousOn a u frame hframe)
  refine ⟨C, hC, fun b z hz ↦ ?_⟩
  have hz' : z - (a : ℂ) ∈ sourceTranslatedOpen a Ω := by
    change z - (a : ℂ) + (a : ℂ) ∈ (Ω : Set ℂ)
    change z ∈ (Ω : Set ℂ) at hz
    simpa only [sub_add_cancel] using hz
  have h := (hb b (z - (a : ℂ))).2 hz'
  rw [sourceTranslatedFrame_direction] at h
  exact (sub_add_cancel z (a : ℂ)) ▸ h


section MovingPair

variable {A : StripData form} {O Ktarget : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O Ktarget)

/-- The literal scalar Hamiltonian of a relative direction in the two-core
family, including its original relative multiplier. -/
def effectiveTranslatedPerturbation (T : ℝ) (c : Λ × Λ) : ContinuationHamiltonian I M :=
  continuationHamiltonianCutoff ⟨fun _ ↦ relativeScale T, contMDiff_const⟩
    (translatedPerturbation Kplus Kminus T c)

theorem effectiveTranslatedPerturbation_direction
    (D : ContinuationData form) (u : C(ChordInterval × ChordInterval, M))
    (T : ℝ) (c : Λ × Λ) (z : R2) :
    continuationHamiltonianDirection D u (effectiveTranslatedPerturbation Kplus Kminus T c) z =
      relativeScale T • continuationHamiltonianDirection D u
        (translatedPerturbation Kplus Kminus T c) z :=
  continuationHamiltonianDirection_cutoff D u _ _ z

theorem effectiveTranslatedPerturbation_left_range {T : ℝ} (hT : 0 < T) (b : Λ) :
    ∃ c : Λ × Λ, effectiveTranslatedPerturbation Kplus Kminus T c =
      shiftHamiltonian (Kplus.perturbation b) T := by
  obtain ⟨c, hc⟩ := translatedPerturbation_left_range Kplus Kminus hT b
  refine ⟨c, ?_⟩
  ext q
  exact hc q

theorem effectiveTranslatedPerturbation_right_range {T : ℝ} (hT : 0 < T) (b : Λ) :
    ∃ c : Λ × Λ, effectiveTranslatedPerturbation Kplus Kminus T c =
      shiftHamiltonian (Kminus.perturbation b) (-T) := by
  obtain ⟨c, hc⟩ := translatedPerturbation_right_range Kplus Kminus hT b
  refine ⟨c, ?_⟩
  ext q
  exact hc q

/-- On either genuinely visited translated core, the actual two-parameter
family has all the required dense native residual directions. The original
families and their selected members are never changed. -/
theorem effectiveTranslatedPerturbation_dense_directions
    (D : ContinuationData form) {T : ℝ} (hT : 0 < T) (left : Bool)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens ℂ}
    (hΩleft : ∀ z ∈ closure sourceCore, z - (T : ℂ) ∈ Ω)
    (hΩright : ∀ z ∈ closure sourceCore, z + (T : ℂ) ∈ Ω)
    {W : Set ℂ} (hW : IsOpen W)
    (hWcore : ∀ z ∈ W, (if left then z + (T : ℂ) else z - (T : ℂ)) ∈ sourceCore)
    (u : C(ChordInterval × ChordInterval, M))
    (hU : ∀ z ∈ W, stripMap u (ρ z) ∈ O)
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    (K : ContinuationHamiltonian I M)
    (hK : HasCompactSupport (K : R2 × M → ℝ))
    (hKW : tsupport (K : R2 × M → ℝ) ⊆ (ρ '' W) ×ˢ univ) :
    ∃ c : ℕ → Λ × Λ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ (Ω : Set ℂ),
      ‖frame z (continuationHamiltonianDirection D u
          (effectiveTranslatedPerturbation Kplus Kminus T (c n)) (ρ z)) -
        frame z (continuationHamiltonianDirection D u K (ρ z))‖ < ε := by
  cases left with
  | false =>
    have hcore : ∀ z ∈ W, z - (T : ℂ) ∈ sourceCore := by
      simpa only [Bool.false_eq_true, ite_false] using hWcore
    obtain ⟨b, hb⟩ := sourceTranslated_dense_directions Kminus D T
      hΩright hW hcore u hU frame hframe K hK hKW
    choose c hc using fun n ↦ effectiveTranslatedPerturbation_right_range Kplus Kminus hT (b n)
    refine ⟨c, fun ε hε ↦ ?_⟩
    filter_upwards [hb ε hε] with n hn
    intro z hz
    rw [hc n]
    exact hn z hz
  | true =>
    have hΩ : ∀ z ∈ closure sourceCore, z + ((-T : ℝ) : ℂ) ∈ Ω := by
      simpa only [Complex.ofReal_neg, sub_eq_add_neg] using hΩleft
    have hcore : ∀ z ∈ W, z - ((-T : ℝ) : ℂ) ∈ sourceCore := by
      simpa only [ite_true, Complex.ofReal_neg, sub_neg_eq_add] using hWcore
    obtain ⟨b, hb⟩ := sourceTranslated_dense_directions Kplus D (-T)
      hΩ hW hcore u hU frame hframe K hK hKW
    choose c hc using fun n ↦ effectiveTranslatedPerturbation_left_range Kplus Kminus hT (b n)
    refine ⟨c, fun ε hε ↦ ?_⟩
    filter_upwards [hb ε hε] with n hn
    intro z hz
    rw [hc n]
    simpa only [neg_neg] using hn z hz

/-- The actual two-core native direction is the sum of the two original
translated directions with the prescribed neck gate. -/
theorem translatedPerturbation_direction_split
    (D : ContinuationData form) (u : C(ChordInterval × ChordInterval, M))
    (T : ℝ) (c : Λ × Λ) (z : R2) :
    continuationHamiltonianDirection D u (translatedPerturbation Kplus Kminus T c) z =
      gate T •
        (continuationHamiltonianDirection D u (shiftHamiltonian (Kplus.perturbation c.1) T) z +
          continuationHamiltonianDirection D u (shiftHamiltonian (Kminus.perturbation c.2) (-T)) z) := by
  have hp : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ shiftHamiltonian (Kplus.perturbation c.1) T (z, y)) (stripMap u z) :=
    (((shiftHamiltonian (Kplus.perturbation c.1) T).contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)).mdifferentiableAt
  have hm : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ shiftHamiltonian (Kminus.perturbation c.2) (-T) (z, y)) (stripMap u z) :=
    (((shiftHamiltonian (Kminus.perturbation c.2) (-T)).contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)).mdifferentiableAt
  unfold continuationHamiltonianDirection
  change D.complexStructure.tangentEndomorphism (z, stripMap u z)
    (form.hamiltonianVectorField
      (gate T • ((fun y ↦ shiftHamiltonian (Kplus.perturbation c.1) T (z, y)) +
        (fun y ↦ shiftHamiltonian (Kminus.perturbation c.2) (-T) (z, y))))
      (stripMap u z)) = _
  rw [form.hamiltonianVectorField_const_smul,
    form.hamiltonianVectorField_add hp hm, map_smul, map_add]

/-- At fixed neck the full independent relative parameter has a linear
bound in every original continuous actual frame. -/
theorem effectiveTranslatedPerturbation_frame_direction_bound
    (D : ContinuationData form) (T : ℝ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens ℂ}
    (hΩleft : ∀ z ∈ closure sourceCore, z - (T : ℂ) ∈ Ω)
    (hΩright : ∀ z ∈ closure sourceCore, z + (T : ℂ) ∈ Ω)
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Λ × Λ) (z : ℂ), z ∈ Ω →
      ‖frame z (continuationHamiltonianDirection D u
        (effectiveTranslatedPerturbation Kplus Kminus T c) (ρ z))‖ ≤ C * ‖c‖ := by
  have hΩ : ∀ z ∈ closure sourceCore, z + ((-T : ℝ) : ℂ) ∈ Ω := by
    simpa only [Complex.ofReal_neg, sub_eq_add_neg] using hΩleft
  obtain ⟨Cp, hCp, hp⟩ := sourceTranslated_frame_direction_bound Kplus D (-T) hΩ u frame hframe
  obtain ⟨Cm, hCm, hm⟩ := sourceTranslated_frame_direction_bound Kminus D T hΩright u frame hframe
  let C := (|relativeScale T| * |gate T|) * (Cp + Cm)
  refine ⟨C, mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_nonneg hCp hCm), fun c z hz ↦ ?_⟩
  have hplus :
      ‖frame z (continuationHamiltonianDirection D u
        (shiftHamiltonian (Kplus.perturbation c.1) T) (ρ z))‖ ≤ Cp * ‖c‖ := by
    have h := (hp c.1 z hz).trans (mul_le_mul_of_nonneg_left (norm_fst_le c) hCp)
    simpa only [neg_neg] using h
  have hminus :
      ‖frame z (continuationHamiltonianDirection D u
        (shiftHamiltonian (Kminus.perturbation c.2) (-T)) (ρ z))‖ ≤ Cm * ‖c‖ :=
    (hm c.2 z hz).trans (mul_le_mul_of_nonneg_left (norm_snd_le c) hCm)
  have hsum :
      ‖frame z (continuationHamiltonianDirection D u
          (shiftHamiltonian (Kplus.perturbation c.1) T) (ρ z)) +
        frame z (continuationHamiltonianDirection D u
          (shiftHamiltonian (Kminus.perturbation c.2) (-T)) (ρ z))‖ ≤
        (Cp + Cm) * ‖c‖ := by
    exact (norm_add_le _ _).trans (by simpa only [add_mul] using add_le_add hplus hminus)
  rw [effectiveTranslatedPerturbation_direction, translatedPerturbation_direction_split,
    map_smul, map_smul, map_add, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    |relativeScale T| * (|gate T| * ‖_‖) ≤
        |relativeScale T| * (|gate T| * ((Cp + Cm) * ‖c‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) (abs_nonneg _)
    _ = C * ‖c‖ := by dsimp only [C]; ring

end MovingPair

end JainFirst.Pairwise.NativeRelativeContinuation

