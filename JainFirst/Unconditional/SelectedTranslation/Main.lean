module

public import JainFirst.Unconditional.SelectedTranslation.Interfaces
public import JainFirst.Unconditional.SelectedEndJets.Main

/-!
# Represented translation jet of the retained section: proofs

For a member `P`, a weight `δ` with `StageWeight G φ P δ`, a stage `s ≠ ∅`, a chord pair and a strip
`u`, with `Cᵤ = selectedSection G φ P hw hs u`:

1. **Uniqueness** (`stripW1p_eq_of_ae_eq`). The weighted domain `StripW1p δ Cᵤ.planes 4` is a
   submodule of `Lp (Fibre × Fibre × Fibre) 4 (volume.restrict openStrip)` (StripSpaces.lean:33), so
   two elements whose jets agree a.e. on the open strip are equal. The jet identity therefore
   determines the element; `selectedOrbit` does not depend on the choice made by `Classical.choose`.
2. **Nonstationary strips** of a height stage: the orbit theorem applied to the retained frame,
   tube, background and coefficient maps (`CompletedPhysicalSection.translationOrbit`,
   SelectedSection/ConsumerFit.lean:104) with the height Hamiltonian `P.height s hs` and the ambient
   end jets at a rate above `δ` of `pairEndJets_of_heightStage` (SelectedEndJets/Main.lean:157). It
   also gives nonvanishing, a normalizing bounded functional and the kernel.
3. **Stationary strips** (`¬ u.Nonstationary`, Floer/StripCore.lean:92): `stripMap u.map` is constant in
   `s`, so the longitudinal ambient derivative vanishes on the open strip, the field
   `mixedStageCompatibleCoreTranslationField` read from `Fᵤ` vanishes there, and the jet of `0` is the
   target jet (`sectionTranslationRepresented_zero`). No end jets are needed.
4. The full stage with disjoint final supports has no chords (`StageWeight`, third part).

So `selectedOrbit` is defined for **every** strip of every stage `s ≠ ∅`, it is the unique element
with the jet identity, it is `0` exactly for stationary strips (`selectedOrbit_ne_zero_iff`), and the
retained linearization kills it for every strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedTranslation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion D
local notation "ν" => (Measure.restrict (volume : Measure (ℝ × ℝ)) Floer.openStrip)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Facts on the strip -/

/-- The closed strip is a neighbourhood of every point of the open strip. -/
theorem closedStrip_mem_nhds_of_openStrip {z : Point} (hz : z ∈ Floer.openStrip) :
    Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

/-- Two fields that agree on the open strip have a.e. equal weighted jets there. -/
theorem stripJet_ae_eq_of_eqOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ)
    {f g : Point → F} (h : EqOn f g Floer.openStrip) :
    stripJet δ f =ᵐ[ν] stripJet δ g := by
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
  have hlocal : ∀ᶠ q in 𝓝 z, q ∈ Floer.openStrip := hopen.mem_nhds hz
  have he : f =ᶠ[𝓝 z] g := hlocal.mono fun _ hw ↦ h hw
  rw [stripJet, stripJet, he.self_of_nhds, he.fderivWithin_eq_of_nhds]

/-- **Uniqueness of the jet reading.** Two elements of the weighted domain with a.e. equal jets on
the open strip are equal. -/
theorem stripW1p_eq_of_ae_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ F} {x y : StripW1p δ planes 4} {J : Point → F × F × F}
    (hx : (x.val : Point → F × F × F) =ᵐ[ν] J) (hy : (y.val : Point → F × F × F) =ᵐ[ν] J) :
    x = y :=
  Subtype.ext (Lp.ext (hx.trans hy.symm))

/-- A function constant along the horizontal line through `z` has zero derivative at `z` in the
direction `(1, 0)` (also when it is not differentiable there). -/
theorem fderiv_horizontal_eq_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Point → F} {z : Point} (hg : ∀ r : ℝ, g (z.1 + r, z.2) = g z) :
    fderiv ℝ g z (1, 0) = 0 := by
  by_cases hd : DifferentiableAt ℝ g z
  · have hγ : HasDerivAt (fun r : ℝ ↦ ((z.1 + r, z.2) : Point)) ((1 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id' (x := (0 : ℝ))).const_add z.1).prodMk (hasDerivAt_const (0 : ℝ) z.2)
    have h₁ : HasDerivAt (g ∘ fun r : ℝ ↦ ((z.1 + r, z.2) : Point)) (fderiv ℝ g z (1, 0)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have h₂ : HasDerivAt (g ∘ fun r : ℝ ↦ ((z.1 + r, z.2) : Point)) 0 0 := by
      have he : (g ∘ fun r : ℝ ↦ ((z.1 + r, z.2) : Point)) = fun _ ↦ g z := funext hg
      rw [he]
      exact hasDerivAt_const 0 (g z)
    exact h₁.unique h₂
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- A strip that is not nonstationary is constant in the translation coordinate. -/
theorem stripMap_eq_of_not_nonstationary {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) (hu : ¬ u.Nonstationary) (x x' y : ℝ) :
    stripMap u.map (x, y) = stripMap u.map (x', y) := by
  simp only [Floer.Strip.Nonstationary, not_exists, not_not] at hu
  exact hu x x' (chordParameter y)

/-- At a stationary strip the longitudinal field read from the frame `T` vanishes on the open
strip. -/
theorem translationField_eq_zero_of_not_nonstationary (axes : D → Vec3) {A : StripData σ}
    {stage : Finset E} {i o : mixedStageChord G A stage} (u : Strip A i o)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
    (hu : ¬ u.Nonstationary) {z : Point} (hz : z ∈ Floer.openStrip) :
    mixedStageCompatibleCoreTranslationField G φ axes u T z = 0 := by
  have hg : ∀ r : ℝ, (ι ∘ stripMap u.map) (z.1 + r, z.2) = (ι ∘ stripMap u.map) z := fun r ↦ by
    simp only [Function.comp_apply]
    rw [stripMap_eq_of_not_nonstationary G u hu (z.1 + r) z.1 z.2]
  unfold mixedStageCompatibleCoreTranslationField
  rw [fderivWithin_of_mem_nhds (closedStrip_mem_nhds_of_openStrip hz), fderiv_horizontal_eq_zero hg,
    map_zero]

/-! ## Any completed physical section -/

section Section

variable {G φ}

/-- On the open strip the target jet is the weighted jet of the longitudinal field read from the
frame `Fᵤ = C.frame` alone (the centre tube frame is determined by `Fᵤ` through the canonical
compact tube). -/
theorem sectionTranslationJet_ae_eq_field {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    sectionTranslationJet C =ᵐ[ν]
      stripJet δ (mixedStageCompatibleCoreTranslationField G φ axes u C.frame) :=
  stripJet_ae_eq_of_eqOn δ (fun _ hz ↦
    (mixedStageCompatibleCoreTranslationField_eq_mfderiv G φ axes u C.frame C.tube
      C.compactTube_eq hz).symm)

/-- At most one element of the domain of `C` represents the translation jet. -/
theorem sectionTranslationRepresented_unique {axes : D → Vec3} {A : StripData σ}
    {stage : Finset E} {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) {x y : StripW1p δ C.planes 4}
    (hx : SectionTranslationRepresented C x) (hy : SectionTranslationRepresented C y) : x = y :=
  stripW1p_eq_of_ae_eq hx hy

/-- At a stationary strip the element `0` represents the translation jet. -/
theorem sectionTranslationRepresented_zero {axes : D → Vec3} {A : StripData σ}
    {stage : Finset E} {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hu : ¬ u.Nonstationary) :
    SectionTranslationRepresented C 0 := by
  have hξ : EqOn (mixedStageCompatibleCoreTranslationField G φ axes u C.frame) 0
      Floer.openStrip :=
    fun _ hz ↦ translationField_eq_zero_of_not_nonstationary G φ axes u C.frame hu hz
  have hz : stripJet δ (0 : Point → Fibre) = 0 := by
    funext z
    simp [stripJet]
  have h₁ : sectionTranslationJet C =ᵐ[ν] 0 :=
    (sectionTranslationJet_ae_eq_field C).trans
      ((stripJet_ae_eq_of_eqOn δ hξ).trans (EventuallyEq.of_eq hz))
  exact (Lp.coeFn_zero (Fibre × Fibre × Fibre) 4 ν).trans h₁.symm

end Section

/-! ## The retained element -/

/-- **Existence for every strip** of every stage `s ≠ ∅` of every member: nonstationary strips of a
height stage by the orbit theorem on the retained section with the proved end jets, stationary strips
by `0`, and no strips at the chordless full stage. Hypotheses: only `hw` and `hs`. -/
theorem exists_selectedOrbit {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    ∃ x : StripW1p δ (selectedSection G φ P hw hs u).planes 4,
      SectionTranslationRepresented (selectedSection G φ P hw hs u) x := by
  by_cases hu : u.Nonstationary
  · rcases stage_trichotomy G s with h | ⟨h, hd⟩ | hh
    · exact absurd h hs
    · subst h
      exact (@IsEmpty.false _ (hw.2.2 hd) i).elim
    · obtain ⟨rate, -, hδr, -, hamb, -⟩ := pairEndJets_of_heightStage G φ P hw hh i o
      obtain ⟨x, -, hx, -, -, -⟩ :=
        (selectedSection G φ P hw hs u).translationOrbit (P.height s hh) hu hδr (hamb u)
      exact ⟨x, hx⟩
  · exact ⟨0, sectionTranslationRepresented_zero _ hu⟩

/-- **The retained represented translation vector** `orbitᵤ` of the strip `u` of the stage `s ≠ ∅`
of the member `P`, at the retained weight `δ`: the element of the retained weighted domain of
`Cᵤ = selectedSection G φ P hw hs u` whose jet is the physical longitudinal vector of `u` in the
retained (centre tube) frame. It is unique (`selectedOrbit_unique`), so the choice is irrelevant. -/
def selectedOrbit {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) : StripW1p δ (selectedSection G φ P hw hs u).planes 4 :=
  Classical.choose (exists_selectedOrbit G φ P hw hs u)

/-- The retained element depends only on `P, δ, s, i, o, u`, not on the proofs. -/
theorem selectedOrbit_proof_irrel {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hw' : StageWeight G φ P δ) (hs' : s ≠ ∅) :
    selectedOrbit G φ P hw hs u = selectedOrbit G φ P hw' hs' u :=
  rfl

/-- The retained element represents the translation jet of `Cᵤ`. -/
theorem selectedOrbit_represented {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    SectionTranslationRepresented (selectedSection G φ P hw hs u) (selectedOrbit G φ P hw hs u) :=
  Classical.choose_spec (exists_selectedOrbit G φ P hw hs u)

/-- **Jet identity (action 1, every strip).** Almost everywhere on the open strip, the retained
element is the `e^{δ|s|}`-weighted jet of the physical longitudinal vector `∂ₛu` read in the tube frame
of the retained section at its centre, exactly as in the orbit theorem. -/
theorem selectedOrbit_jet {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    ((selectedOrbit G φ P hw hs u).val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ ((selectedSection G φ P hw hs u).tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) :=
  selectedOrbit_represented G φ P hw hs u

/-- The same jet identity, read from the retained frame `Fᵤ = Cᵤ.frame` alone: the field
`mixedStageCompatibleCoreTranslationField G φ a u Fᵤ` (the longitudinal ambient derivative of `u`
in the ambient reader of `Fᵤ`). -/
theorem selectedOrbit_jet_field {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    ((selectedOrbit G φ P hw hs u).val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (mixedStageCompatibleCoreTranslationField G φ a u
        (selectedSection G φ P hw hs u).frame) :=
  (selectedOrbit_represented G φ P hw hs u).trans (sectionTranslationJet_ae_eq_field _)

/-- **Uniqueness.** Every element of the retained domain with the jet identity is the retained
element. -/
theorem selectedOrbit_unique {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (x : StripW1p δ (selectedSection G φ P hw hs u).planes 4)
    (hx : (x.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ ((selectedSection G φ P hw hs u).tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0)))) :
    x = selectedOrbit G φ P hw hs u :=
  sectionTranslationRepresented_unique _ hx (selectedOrbit_represented G φ P hw hs u)

/-- Action 1 in the form `∃!`. -/
theorem existsUnique_selectedOrbit {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    ∃! x : StripW1p δ (selectedSection G φ P hw hs u).planes 4,
      SectionTranslationRepresented (selectedSection G φ P hw hs u) x :=
  ⟨selectedOrbit G φ P hw hs u, selectedOrbit_represented G φ P hw hs u,
    fun x hx ↦ selectedOrbit_unique G φ P hw hs u x hx⟩

/-- At a stationary strip the retained element is `0`. -/
theorem selectedOrbit_eq_zero_of_not_nonstationary {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hu : ¬ u.Nonstationary) :
    selectedOrbit G φ P hw hs u = 0 :=
  (selectedOrbit_unique G φ P hw hs u 0 (sectionTranslationRepresented_zero _ hu)).symm

/-- At a nonstationary strip of a height stage: the retained element is nonzero, a bounded
functional on the retained domain takes the value `1` on it, and the retained linearization kills
it. It is the orbit of `CompletedPhysicalSection.translationOrbit` by uniqueness. -/
theorem selectedOrbit_translation {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hh : HeightStage G s) (hu : u.Nonstationary) :
    selectedOrbit G φ P hw hs u ≠ 0 ∧
      (∃ slice : StripW1p δ (selectedSection G φ P hw hs u).planes 4 →L[ℝ] ℝ,
        slice (selectedOrbit G φ P hw hs u) = 1) ∧
      (selectedSection G φ P hw hs u).linearization (selectedOrbit G φ P hw hs u) = 0 := by
  obtain ⟨rate, -, hδr, -, hamb, -⟩ := pairEndJets_of_heightStage G φ P hw hh i o
  obtain ⟨x, slice, hx, hne, h₁, hk⟩ :=
    (selectedSection G φ P hw hs u).translationOrbit (P.height s hh) hu hδr (hamb u)
  rw [← selectedOrbit_unique G φ P hw hs u x hx]
  exact ⟨hne, ⟨slice, h₁⟩, hk⟩

/-- **Action 2.** At every nonstationary strip the retained element is nonzero. -/
theorem selectedOrbit_ne_zero {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hu : u.Nonstationary) : selectedOrbit G φ P hw hs u ≠ 0 := by
  rcases stage_trichotomy G s with h | ⟨h, hd⟩ | hh
  · exact absurd h hs
  · subst h
    exact (@IsEmpty.false _ (hw.2.2 hd) i).elim
  · exact (selectedOrbit_translation G φ P hw hs u hh hu).1

/-- At every nonstationary strip a bounded functional on the retained domain takes the value `1` on
the retained element. -/
theorem selectedOrbit_slice {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hu : u.Nonstationary) :
    ∃ slice : StripW1p δ (selectedSection G φ P hw hs u).planes 4 →L[ℝ] ℝ,
      slice (selectedOrbit G φ P hw hs u) = 1 := by
  rcases stage_trichotomy G s with h | ⟨h, hd⟩ | hh
  · exact absurd h hs
  · subst h
    exact (@IsEmpty.false _ (hw.2.2 hd) i).elim
  · exact (selectedOrbit_translation G φ P hw hs u hh hu).2.1

/-- For every strip the retained linearization kills the retained element. -/
theorem selectedOrbit_linearization {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    (selectedSection G φ P hw hs u).linearization (selectedOrbit G φ P hw hs u) = 0 := by
  by_cases hu : u.Nonstationary
  · rcases stage_trichotomy G s with h | ⟨h, hd⟩ | hh
    · exact absurd h hs
    · subst h
      exact (@IsEmpty.false _ (hw.2.2 hd) i).elim
    · exact (selectedOrbit_translation G φ P hw hs u hh hu).2.2
  · rw [selectedOrbit_eq_zero_of_not_nonstationary G φ P hw hs u hu, map_zero]

/-- The retained element vanishes exactly at the stationary strips. -/
theorem selectedOrbit_ne_zero_iff {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) : selectedOrbit G φ P hw hs u ≠ 0 ↔ u.Nonstationary :=
  ⟨fun h ↦ by_contra fun hu ↦ h (selectedOrbit_eq_zero_of_not_nonstationary G φ P hw hs u hu),
    selectedOrbit_ne_zero G φ P hw hs u⟩

/-! ## The two actions -/

/-- **Action `mixed-regularity--translation-jet-nonzero`.** For every member, weight, stage `s ≠ ∅`,
chord pair and nonstationary strip, the retained element `selectedOrbit` (the same `orbitᵤ`) is
nonzero. -/
def TranslationJetNonzeroAction : Prop :=
  ∀ (a : D → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) i o), u.Nonstationary → selectedOrbit G φ P hw hs u ≠ 0

/-- Action `mixed-regularity--represented-translation-jet`, for every strip. -/
theorem representedTranslationJetAction : RepresentedTranslationJetAction G φ :=
  fun _ _ _ _ P _ hw _ hs _ _ u ↦ existsUnique_selectedOrbit G φ P hw hs u

/-- Action `mixed-regularity--translation-jet-nonzero`. -/
theorem translationJetNonzeroAction : TranslationJetNonzeroAction G φ :=
  fun _ _ _ _ P _ hw _ hs _ _ u hu ↦ selectedOrbit_ne_zero G φ P hw hs u hu

/-! ## Order of choices (part D) -/

/-- The represented translation vectors of one member at one weight: `δ` is a weight of `P`, and for
that weight every strip of every stage `s ≠ ∅` has exactly one represented element, the retained
element is killed by the retained linearization, and it is nonzero at nonstationary strips. -/
def MemberTranslation {a : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) :
    Prop :=
  ∃ hw : StageWeight G φ P δ, ∀ (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) i o),
    (∃! x : StripW1p δ (selectedSection G φ P hw hs u).planes 4,
      SectionTranslationRepresented (selectedSection G φ P hw hs u) x) ∧
    (selectedSection G φ P hw hs u).linearization (selectedOrbit G φ P hw hs u) = 0 ∧
    (u.Nonstationary → selectedOrbit G φ P hw hs u ≠ 0)

/-- Every weight of a member gives its represented translation vectors. -/
theorem memberTranslation_of_stageWeight {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) :
    MemberTranslation G φ P δ :=
  ⟨hw, fun _ hs _ _ u ↦ ⟨existsUnique_selectedOrbit G φ P hw hs u,
    selectedOrbit_linearization G φ P hw hs u, selectedOrbit_ne_zero G φ P hw hs u⟩⟩

/-- For every cap `ε` of the axes and every `δ ∈ (0, ε)`, at the weight `stageWeight_of_cap`, every
strip of every stage `s ≠ ∅` of every member of every class over the axes: the jet identity, the
kernel, and nonvanishing at nonstationary strips. -/
theorem selectedOrbit_of_cap {a : D → Vec3} {ε : ℝ} (hcap : HeightWeightCap G φ a ε) {δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    SectionTranslationRepresented (selectedSection G φ P (stageWeight_of_cap G φ hcap hδ hδε P) hs u)
        (selectedOrbit G φ P (stageWeight_of_cap G φ hcap hδ hδε P) hs u) ∧
      (selectedSection G φ P (stageWeight_of_cap G φ hcap hδ hδε P) hs u).linearization
        (selectedOrbit G φ P (stageWeight_of_cap G φ hcap hδ hδε P) hs u) = 0 ∧
      (u.Nonstationary → selectedOrbit G φ P (stageWeight_of_cap G φ hcap hδ hδε P) hs u ≠ 0) :=
  ⟨selectedOrbit_represented G φ P _ hs u, selectedOrbit_linearization G φ P _ hs u,
    selectedOrbit_ne_zero G φ P _ hs u⟩

/-- For a cap of the axes and a weight below it, every member has its represented translation
vectors. -/
theorem memberTranslation_of_cap {a : D → Vec3} {ε : ℝ} (hcap : HeightWeightCap G φ a ε) {δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) :
    MemberTranslation G φ P δ :=
  memberTranslation_of_stageWeight G φ P (stageWeight_of_cap G φ hcap hδ hδε P)

/-- From the cap: for generic axes there is a cap `ε` such that every `δ ∈ (0, ε)` gives every
member of every class over the axes its represented translation vectors. -/
def TranslationBelowCap : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∃ ε : ℝ, HeightWeightCap G φ a ε ∧
    ∀ δ : ℝ, 0 < δ → δ < ε →
      ∀ {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
        (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL),
        MemberTranslation G φ P δ

/-- The order of choices: axes `a` → cap `ε` → local selection at the cap (as in
`SelectedWeightOrder` / `EndJetsOrder`) → every member `P` → every stage `s ≠ ∅` → every chord pair →
every strip → its represented translation vector. -/
def TranslationOrder : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∃ ε : ℝ, HeightWeightCap G φ a ε ∧
    ∀ {εL : ℝ} (R : ℝ → ℝ → TrineAmbient.TrineKleinHilbertHeightFamily εL →
        JainFirst.Analysis.HilbertParameters → Prop),
      (∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
          (aL : JainFirst.Analysis.HilbertParameters), R rate δ F aL) →
      ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < ε ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
          (aL : JainFirst.Analysis.HilbertParameters),
          R rate δ F aL ∧ ∀ P : OrdinaryStageFamily G φ a F aL, MemberTranslation G φ P δ

/-- From the cap (through `heightWeightCap_exists` and `stageWeight_of_cap`). -/
theorem translationBelowCap : TranslationBelowCap G φ := by
  intro a ha
  obtain ⟨ε, hcap⟩ := heightWeightCap_exists G φ ha
  exact ⟨ε, hcap, fun δ hδ hδε _ _ _ P ↦ memberTranslation_of_cap G φ hcap hδ hδε P⟩

/-- The order of choices (through `selectedWeightOrder`). -/
theorem translationOrder : TranslationOrder G φ := by
  intro a ha
  obtain ⟨ε, hcap, hord⟩ := selectedWeightOrder G φ a ha
  refine ⟨ε, hcap, ?_⟩
  intro εL R hsel
  obtain ⟨rate, hrate, δ, hδ, hδε, F, aL, hR, hP⟩ := hord R hsel
  exact ⟨rate, hrate, δ, hδ, hδε, F, aL, hR,
    fun P ↦ memberTranslation_of_stageWeight G φ P (hP P)⟩

/-- The proved content of the two actions, with the cap and the order of choices. -/
theorem selectedTranslation :
    RepresentedTranslationJetAction G φ ∧ TranslationJetNonzeroAction G φ ∧
      TranslationBelowCap G φ ∧ TranslationOrder G φ :=
  ⟨representedTranslationJetAction G φ, translationJetNonzeroAction G φ, translationBelowCap G φ,
    translationOrder G φ⟩

end JainFirst.Unconditional.SelectedTranslation
