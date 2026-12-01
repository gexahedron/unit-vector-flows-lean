module

public import JainFirst.Unconditional.Perturbation.Prescription
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyCoherentData
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# Stable-arity relative extension (node `hamiltonian-relative-extension`, HRE-2)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, Lemma 9.5 with §9i: consistent
choices of perturbation data exist, by induction on the arity; at arity `d₀` the datum is
prescribed near the boundary faces by the data of the lower arities (exact agreement on the thin
parts and smooth extension with the glued values at zero gluing parameters) and is extended over
the rest of the domain space. Remark 9.6: no agreement on the thick parts is imposed.

In the native interface the prescription read on a plumbing patch of parent arity `n` and
component arity `m < n` is the clause `NativeInterface.SewingCompatible`. The construction
realizing the induction is the block-seed construction: the arity-`n` datum is the block
propagation of the lower seeds plus a free own seed of arity `n`.

* `SewingWitness`: the body of `SewingCompatible` for given smooth extensions.
* `SameFaceReadings D D' C`: equal thin pullbacks, equal parent structures on the thin part, and
  equal nodal values of all smooth extensions, on the patch `C`.
* `sameFaceReadings_of_sameFacePrescription`: geometries with the same prescription at arity `n`
  read the same faces on every patch of parent arity `n` and component arity below `n`.
* `blockSeed_relativeExtension` (**Lemma 9.5, stable arities, block-seed class**): for arbitrary
  pair data with `J` at both end times, arbitrary smooth lower seeds and an arbitrary smooth own
  seed `θ` of arity `n ≥ 2`, there is a geometry with the same prescription at arity `n`, realized
  coherent on the harmonic atlas (exact ends, boundary restriction, boundary structures,
  equivariance, smooth domain dependence, component limits, boundary-node consistency, exact thin
  agreement and smooth nodal extension at every corner), whose arity-`n` Hamiltonian form is the
  block propagation of the prescription plus exactly `blockSeedHamiltonian n θ`, with unchanged
  almost complex structures.
* `selectedGeometry_relativeExtension`: the selected family: parameters agreeing below arity `n`
  are coherent, prescribe the same faces and read the same faces on every arity-`n` patch.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Perturbation

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => V5.Native.HamiltonianSeedParameters

section Readings

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The body of `NativeInterface.SewingCompatible` for given smooth extensions `A`, `B`, `Jₛ`
(thin agreement and nodal values in the actual plumbing coordinates). -/
@[expose] def SewingWitness (D : FloerGeometry (form := form) L) {q b n m : ℕ}
    (C : SewingPatch O q b n m) (A B : (SewingParameters q b × ℂ) → M → ℝ)
    (Jₛ : (SewingParameters q b × ℂ) → SmoothAlmostComplexStructure I M) : Prop :=
  ContMDiffOn ((𝓘(ℝ, SewingParameters q b × ℂ)).prod I) 𝓘(ℝ) ∞
      (fun p ↦ A p.1 p.2) (C.region ×ˢ univ) ∧
    ContMDiffOn ((𝓘(ℝ, SewingParameters q b × ℂ)).prod I) 𝓘(ℝ) ∞
      (fun p ↦ B p.1 p.2) (C.region ×ˢ univ) ∧
    ContMDiffOn ((𝓘(ℝ, SewingParameters q b × ℂ)).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((Jₛ p.1).toEndomorphism p.2)) (C.region ×ˢ univ) ∧
    (∀ p z, (p, z) ∈ C.region → SewingPositive p →
      (∀ x, A (p, z) x = sewingPullback D C p z 1 x ∧
        B (p, z) x = sewingPullback D C p z Complex.I x) ∧
      Jₛ (p, z) = (D.polygonData n C.parentLabels (C.parentDomain p)).complexStructure
        (C.embed p z)) ∧
    (∀ p z, (p, z) ∈ C.region → SewingNodal p →
      let Q := D.polygonData m C.componentLabels (C.componentDomain p)
      (∀ x, A (p, z) x = Q.hamiltonianReal z x ∧
        B (p, z) x = Q.hamiltonianImag z x) ∧ Jₛ (p, z) = Q.complexStructure z) ∧
    ∀ p z, (p, z) ∈ C.thin → SewingPositive p →
      let Q := D.polygonData m C.componentLabels (C.componentDomain p)
      (∀ v x, sewingPullback D C p z v x = oneForm Q z v x) ∧
      (D.polygonData n C.parentLabels (C.parentDomain p)).complexStructure
        (C.embed p z) = Q.complexStructure z

theorem sewingCompatible_iff_exists_witness (D : FloerGeometry (form := form) L) {q b n m : ℕ}
    (C : SewingPatch O q b n m) :
    SewingCompatible D C ↔ ∃ A B Jₛ, SewingWitness D C A B Jₛ :=
  Iff.rfl

/-- Two geometries read the same faces on the plumbing patch `C`: equal parent pullbacks and
equal parent structures on the thin part (positive gluing parameters), and equal nodal values of
all smooth extensions (zero gluing parameters). -/
@[expose] def SameFaceReadings (D D' : FloerGeometry (form := form) L) {q b n m : ℕ}
    (C : SewingPatch O q b n m) : Prop :=
  (∀ p z, (p, z) ∈ C.thin → SewingPositive p → ∀ v x,
    sewingPullback D C p z v x = sewingPullback D' C p z v x) ∧
  (∀ p z, (p, z) ∈ C.thin → SewingPositive p →
    (D.polygonData n C.parentLabels (C.parentDomain p)).complexStructure (C.embed p z) =
      (D'.polygonData n C.parentLabels (C.parentDomain p)).complexStructure (C.embed p z)) ∧
  ∀ (A B A' B' : (SewingParameters q b × ℂ) → M → ℝ)
    (Jₛ Jₛ' : (SewingParameters q b × ℂ) → SmoothAlmostComplexStructure I M),
    SewingWitness D C A B Jₛ → SewingWitness D' C A' B' Jₛ' →
    ∀ p z, (p, z) ∈ C.region → SewingNodal p →
      (∀ x, A (p, z) x = A' (p, z) x ∧ B (p, z) x = B' (p, z) x) ∧ Jₛ (p, z) = Jₛ' (p, z)

/-- **Face readings are determined by the prescription.** On a patch of parent arity `n` and
component arity `m < n`, two sewing-compatible geometries with the same prescription at arity `n`
read the same faces. -/
theorem sameFaceReadings_of_sameFacePrescription {q b n m : ℕ} (C : SewingPatch O q b n m)
    (hm : m < n) {D D' : FloerGeometry (form := form) L} (hP : SameFacePrescription D D' n)
    (hD : SewingCompatible D C) (hD' : SewingCompatible D' C) :
    SameFaceReadings D D' C := by
  have hQ (p : SewingParameters q b) :
      D.polygonData m C.componentLabels (C.componentDomain p) =
        D'.polygonData m C.componentLabels (C.componentDomain p) :=
    hP.2 m hm C.componentLabels (C.componentDomain p)
  obtain ⟨A₀, B₀, J₀, hW⟩ := (sewingCompatible_iff_exists_witness D C).mp hD
  obtain ⟨A₀', B₀', J₀', hW'⟩ := (sewingCompatible_iff_exists_witness D' C).mp hD'
  refine ⟨fun p z hz hp v x ↦ ?_, fun p z hz hp ↦ ?_, ?_⟩
  · rw [(hW.2.2.2.2.2 p z hz hp).1 v x, (hW'.2.2.2.2.2 p z hz hp).1 v x, hQ p]
  · rw [(hW.2.2.2.2.2 p z hz hp).2, (hW'.2.2.2.2.2 p z hz hp).2, hQ p]
  · intro A B A' B' Jₛ Jₛ' hA hA' p z hz hp
    obtain ⟨hAB, hJ⟩ := hA.2.2.2.2.1 p z hz hp
    obtain ⟨hAB', hJ'⟩ := hA'.2.2.2.2.1 p z hz hp
    refine ⟨fun x ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [(hAB x).1, (hAB' x).1, hQ p]
    · rw [(hAB x).2, (hAB' x).2, hQ p]
    · rw [hJ, hJ', hQ p]

/-- The sewing-compatibility clause of a realized coherent geometry, on one atlas patch. -/
theorem coherent_sewingCompatible {D : FloerGeometry (form := form) L}
    {atlas : ∀ q b n m, Set (SewingPatch O q b n m)} {transition}
    {J : O → SmoothAlmostComplexStructure I M} (h : V2.Coherent D atlas transition J)
    {q b n m : ℕ} {C : SewingPatch O q b n m} (hC : C ∈ atlas q b n m) : SewingCompatible D C :=
  h.2.2.2.1.2.2.2.2.2.2.2 q b n m C hC

/-- Two realized coherent geometries with the same prescription at arity `n` read the same faces
on every atlas patch of parent arity `n` and component arity below `n`. -/
theorem coherent_sameFaceReadings {D D' : FloerGeometry (form := form) L}
    {atlas : ∀ q b n m, Set (SewingPatch O q b n m)} {transition}
    {J : O → SmoothAlmostComplexStructure I M} (h : V2.Coherent D atlas transition J)
    (h' : V2.Coherent D' atlas transition J) {n : ℕ} (hP : SameFacePrescription D D' n)
    {q b m : ℕ} {C : SewingPatch O q b n m} (hC : C ∈ atlas q b n m) (hm : m < n) :
    SameFaceReadings D D' C :=
  sameFaceReadings_of_sameFacePrescription C hm hP (coherent_sewingCompatible h hC)
    (coherent_sewingCompatible h' hC)

end Readings

/-! ### Lemma 9.5 in the stable arities, for the whole block-seed class -/

section Block

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Replacing the seed of one arity keeps the joint smoothness of the seed family. -/
theorem update_seed_smooth (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))
    (n : ℕ) (θ : ℂ → M → ℂ →L[ℝ] ℝ)
    (hθ : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ θ p.1 p.2 v)) :
    ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ update η n θ r p.1 p.2 v) := by
  intro r v
  by_cases hr : r = n
  · subst hr
    simpa only [update_self] using hθ v
  · simpa only [update_of_ne hr] using hη r v

omit [FiniteDimensional ℝ E] in
/-- The arity-`n` block-seed form after replacing the own seed: block propagation of the lower
seeds plus the own seed. -/
theorem blockSeedFamilyFloerGeometry_update_form (D : FloerGeometry (form := form) L)
    (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))
    {n : ℕ} (hn : 2 ≤ n) (θ : ℂ → M → ℂ →L[ℝ] ℝ)
    (hθ : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ θ p.1 p.2 v))
    (X : Fin (n + 1) → O) (d : PolygonDomain n) (z : ℂ) (x : M) :
    ((blockSeedFamilyFloerGeometry (update η n θ) (update_seed_smooth η hη n θ hθ) D).polygonData
        n X d).hamiltonianForm z x =
      (D.polygonData n X d).hamiltonianForm z x +
        ∑ r ∈ Finset.Ico 2 n, blockSeedHamiltonian r (η r) d z x +
        blockSeedHamiltonian n θ d z x := by
  rw [blockSeedFamilyFloerGeometry_form, blockSeedFamilyHamiltonian, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_succ_top hn, update_self, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [update_of_ne (Finset.mem_Ico.mp hr).2.ne]

include hJ in
/-- **HRE-2: Seidel's Lemma 9.5 in the stable arities, for the block-seed class.** Fix pair data
`P` with the structure `J` at both end times, arbitrary smooth lower seeds `η` (they prescribe the
faces at arity `n`) and an arbitrary smooth own seed `θ` of arity `n ≥ 2`. There is a geometry
`D'` which (1) has the same prescription at arity `n` as the block-seed geometry of `η`; (2) is
realized coherent on the harmonic atlas: exact ends, vanishing boundary perturbation, boundary
structures, equivariance, smooth domain dependence, V4 component limits, boundary-node consistency,
exact thin agreement and smooth extension with the component values at every corner of every
plumbing patch, atlas and corner-overlap realization; (3) has arity-`n` Hamiltonian form equal to
the block propagation of the prescription plus exactly `blockSeedHamiltonian n θ`; (4) has the
unchanged almost complex structures. -/
theorem blockSeed_relativeExtension
    (h₀ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (0, x) = J.toEndomorphism x)
    (h₁ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (1, x) = J.toEndomorphism x)
    (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))
    {n : ℕ} (hn : 2 ≤ n) (θ : ℂ → M → ℂ →L[ℝ] ℝ)
    (hθ : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ θ p.1 p.2 v)) :
    ∃ D' : FloerGeometry (form := form) L,
      SameFacePrescription D'
        (blockSeedFamilyFloerGeometry η hη (blockFloerGeometry P J hJ degree)) n ∧
      V2.Coherent D' (affineNormalizedCenteredAtlas O) (affineNormalizedCenteredCornerTransition O)
        (fun _ ↦ J) ∧
      (∀ (X : Fin (n + 1) → O) (d : PolygonDomain n) (z : ℂ) (x : M),
        (D'.polygonData n X d).hamiltonianForm z x =
          ((blockFloerGeometry P J hJ degree).polygonData n X d).hamiltonianForm z x +
            ∑ r ∈ Finset.Ico 2 n, blockSeedHamiltonian r (η r) d z x +
            blockSeedHamiltonian n θ d z x) ∧
      ∀ (X : Fin (n + 1) → O) (d : PolygonDomain n),
        (D'.polygonData n X d).complexStructure =
          ((blockFloerGeometry P J hJ degree).polygonData n X d).complexStructure := by
  let hu := update_seed_smooth η hη n θ hθ
  refine ⟨blockSeedFamilyFloerGeometry (update η n θ) hu (blockFloerGeometry P J hJ degree),
    blockSeedFamilyFloerGeometry_sameFacePrescription _ hu hη
      (fun r hr ↦ update_of_ne hr.ne θ η),
    blockSeedFamilyFloerGeometry_realizedCoherent P J hJ degree (update η n θ) hu h₀ h₁,
    fun X d z x ↦ blockSeedFamilyFloerGeometry_update_form _ η hη hn θ hθ X d z x,
    fun X d ↦ blockSeedFamilyFloerGeometry_structure _ hu _ X d⟩

include hJ in
/-- The face readings of all extensions of one block prescription coincide: two block-seed
geometries whose seeds agree below arity `n` are realized coherent, prescribe the same faces and
read the same faces on every atlas patch of parent arity `n` and component arity below `n`. -/
theorem blockSeed_sameFaceReadings
    (h₀ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (0, x) = J.toEndomorphism x)
    (h₁ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (1, x) = J.toEndomorphism x)
    {η η' : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))
    (hη' : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η' r p.1 p.2 v))
    {n : ℕ} (h : ∀ r, r < n → η r = η' r) {q b m : ℕ} {C : SewingPatch O q b n m}
    (hC : C ∈ affineNormalizedCenteredAtlas O q b n m) (hm : m < n) :
    SameFaceReadings (blockSeedFamilyFloerGeometry η hη (blockFloerGeometry P J hJ degree))
      (blockSeedFamilyFloerGeometry η' hη' (blockFloerGeometry P J hJ degree)) C :=
  coherent_sameFaceReadings
    (blockSeedFamilyFloerGeometry_realizedCoherent P J hJ degree η hη h₀ h₁)
    (blockSeedFamilyFloerGeometry_realizedCoherent P J hJ degree η' hη' h₀ h₁)
    (blockSeedFamilyFloerGeometry_sameFacePrescription _ hη hη' h) hC hm

end Block

/-! ### The selected family -/

section Selected

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Atlas" => affineNormalizedCenteredAtlas (Option V2.Label)
local notation "Transition" => affineNormalizedCenteredCornerTransition (Option V2.Label)
local notation "J₀" => V4.potentialProductStructure (Dart E)

/-- **HRE-2 for the selected family.** Seed parameters that agree below arity `n` give realized
coherent geometries on the harmonic atlas with the product structure, prescribe the same faces at
arity `n`, and read the same faces on every atlas patch of parent arity `n` and component arity
below `n`. Every member of the fibre is therefore a relative extension of one prescription. -/
theorem selectedGeometry_relativeExtension {n : ℕ} {a a' : Λ} (h : AgreeBelow n a a') :
    SameFacePrescription (Polygon.selectedGeometry G φ a) (Polygon.selectedGeometry G φ a') n ∧
      V2.Coherent (Polygon.selectedGeometry G φ a) Atlas Transition (fun _ ↦ J₀) ∧
      V2.Coherent (Polygon.selectedGeometry G φ a') Atlas Transition (fun _ ↦ J₀) ∧
      ∀ q b m (C : SewingPatch (Option V2.Label) q b n m), C ∈ Atlas q b n m → m < n →
        SameFaceReadings (Polygon.selectedGeometry G φ a) (Polygon.selectedGeometry G φ a') C := by
  have hP := selectedGeometry_sameFacePrescription G φ h
  have hD := Polygon.selectedGeometry_realizedCoherent G φ a
  have hD' := Polygon.selectedGeometry_realizedCoherent G φ a'
  exact ⟨hP, hD, hD', fun _ _ _ _ hC hm ↦ coherent_sameFaceReadings hD hD' hP hC hm⟩

end Selected

end JainFirst.Unconditional.Perturbation
