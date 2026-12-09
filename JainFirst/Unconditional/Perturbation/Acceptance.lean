module

public import JainFirst.Unconditional.Perturbation.RelativeExtension
public import JainFirst.Unconditional.Perturbation.RelativeDensity
public import JainFirst.Unconditional.Perturbation.VectorFieldDensity
public import JainFirst.Unconditional.Perturbation.LowArity
public import JainFirst.Unconditional.Perturbation.RegularityPremises

/-!
# Node `hamiltonian-relative-extension`: the assembled acceptance theorem

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9i (consistency), Lemma 9.5
(consistent choices extend inductively over the compactified domain spaces, relative to their
values near the boundary faces), §9k (the admissible deformations: supported away from the ends
and the thin parts, keeping the faces, essentially arbitrary on a nonempty open set of each
fibre) and Remark 9.9 (a dense Banach space of deformations suffices).

`selectedSeed_relativeHamiltonianExtension` states, for the literal selected seed family
`D⋆ a = Polygon.selectedGeometry G φ a` (`a ∈ ℓ¹`), on the harmonic atlas with the product structure:

1. *(HRE-1/HRE-2, faces of the family)* parameters that agree below arity `n` prescribe the same
   faces at arity `n`, are realized coherent, and read the same faces on every atlas patch of
   parent arity `n` and component arity below `n`;
2. *(HRE-2, Lemma 9.5 for the block-seed class over the selected pairs)* for arbitrary smooth lower
   seeds and an arbitrary smooth own seed `θ` of arity `n ≥ 2` there is a realized coherent geometry
   with the same prescription at arity `n`, arity-`n` form equal to the block propagation of the
   prescription plus exactly `blockSeedHamiltonian n θ`, and unchanged structures;
3. *(HRE-3, supported directions)* an increment supported on the arity-`n` coordinates keeps the
   lower coordinates, changes the arity-`n` form by exactly its own-arity seed action, and leaves
   the form unchanged off the compact body support;
4. *(HRE-3, relative density, C¹ in the target)* the free region of every domain is a nonempty open
   subset of the open disc; for every smooth covector field `K` supported in it, the family of its
   Hamiltonian vector fields `(z, v, x) ↦ X_{K(z,·)(v)}(x)` lies in the closure (convergence at all
   points at once) of the Hamiltonian vector-field variations of such increments; and `K` is the
   own-arity action of a smooth seed every (C¹) neighbourhood of which contains the seed field of
   such an increment (the C¹ seed density transported through the parameter action). The uniform
   C⁰ approximation `selectedGeometry_relativeDensity` is a separate, weaker consequence and is not
   part of this statement;
5. *(HRE-4)* arities zero and one are frozen; arity one has its own regular pair family;
6. *(HRE-5)* `CoherentRegularityAcceptance` for the selected family at `a⋆` is equivalent to the
   residual genericity clause alone.

Not supplied (other nodes): the nullary family (node `nullary-data`), the genericity clause
(node `polygon-regularity`), the energy bound (node `energy-area-bound`).
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold
  TauCeti.ManifoldWeakWhitney

namespace JainFirst.Unconditional.Perturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => V5.Native.HamiltonianSeedParameters

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "Atlas" => affineNormalizedCenteredAtlas (Option V2.Label)
local notation "Transition" => affineNormalizedCenteredCornerTransition (Option V2.Label)
local notation "J₀" => V4.potentialProductStructure (Dart E)
local notation "D⋆" => Polygon.selectedGeometry G φ

/-- **The node `hamiltonian-relative-extension`** for the literal selected seed family. -/
theorem selectedSeed_relativeHamiltonianExtension :
    -- HRE-1/HRE-2: one prescription per fibre, coherent members, equal face readings
    (∀ (n : ℕ) (a a' : Λ), AgreeBelow n a a' →
      SameFacePrescription (D⋆ a) (D⋆ a') n ∧
        V2.Coherent (D⋆ a) Atlas Transition (fun _ ↦ J₀) ∧
        V2.Coherent (D⋆ a') Atlas Transition (fun _ ↦ J₀) ∧
        ∀ q b m (C : SewingPatch Label q b n m), C ∈ Atlas q b n m → m < n →
          SameFaceReadings (D⋆ a) (D⋆ a') C) ∧
    -- HRE-2: Lemma 9.5 in the stable arities for every block prescription over the selected pairs
    (∀ (η : ℕ → ℂ → Mₛ → ℂ →L[ℝ] ℝ)
      (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ) ∞ (fun p : ℂ × Mₛ ↦ η r p.1 p.2 v))
      {n : ℕ} (_ : 2 ≤ n) (θ : ℂ → Mₛ → ℂ →L[ℝ] ℝ)
      (_ : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ) ∞ (fun p : ℂ × Mₛ ↦ θ p.1 p.2 v)),
      ∃ D' : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G),
        SameFacePrescription D' (blockSeedFamilyFloerGeometry η hη (Polygon.selectedBlockGeometry G φ)) n ∧
        V2.Coherent D' Atlas Transition (fun _ ↦ J₀) ∧
        (∀ (X : Fin (n + 1) → Label) (d : PolygonDomain n) (z : ℂ) (x : Mₛ),
          (D'.polygonData n X d).hamiltonianForm z x =
            ((Polygon.selectedBlockGeometry G φ).polygonData n X d).hamiltonianForm z x +
              ∑ r ∈ Finset.Ico 2 n, blockSeedHamiltonian r (η r) d z x +
              blockSeedHamiltonian n θ d z x) ∧
        ∀ (X : Fin (n + 1) → Label) (d : PolygonDomain n),
          (D'.polygonData n X d).complexStructure =
            ((Polygon.selectedBlockGeometry G φ).polygonData n X d).complexStructure) ∧
    -- HRE-3: supported own-arity directions
    (∀ (a : Λ) {n : ℕ} (_ : 2 ≤ n) (b : Λ), ArityOnly n b →
      AgreeBelow n a (a + b) ∧
      (∀ (X : Fin (n + 1) → Label) (d : PolygonDomain n) (z : ℂ) (x : Mₛ),
        ((D⋆ (a + b)).polygonData n X d).hamiltonianForm z x =
          ((D⋆ a).polygonData n X d).hamiltonianForm z x +
            blockSeedHamiltonian n (Polygon.selectedSeed E n b) d z x) ∧
      ∀ (X : Fin (n + 1) → Label) (d : PolygonDomain n) (z : ℂ), z ∈ d.surface →
        z ∉ blockBodyCompactSupport d → ∀ x : Mₛ,
          ((D⋆ (a + b)).polygonData n X d).hamiltonianForm z x =
            ((D⋆ a).polygonData n X d).hamiltonianForm z x) ∧
    -- HRE-3: the free region and relative density
    (∀ {n : ℕ} (hn : 2 ≤ n) (d : PolygonDomain n),
      IsOpen (blockSeedFreeRegion d hn) ∧ (blockSeedFreeRegion d hn).Nonempty ∧
        blockSeedFreeRegion d hn ⊆ openDisc) ∧
    -- HRE-3: density of the Hamiltonian vector-field variations (C¹ in the target), pointwise
    -- convergence at all points of the surface, all directions and all target points at once
    (∀ (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d : PolygonDomain n)
      (K : ℂ → Mₛ → ℂ →L[ℝ] ℝ),
      (∀ v, ContMDiff (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ) ∞ (fun p : ℂ × Mₛ ↦ K p.1 p.2 v)) →
      (∀ z ∉ blockSeedFreeRegion d hn, ∀ x, K z x = 0) →
      (fun p : {p : ℂ × ℂ × Mₛ // p.1 ∈ d.surface} ↦
          SmoothTwoForm.hamiltonianVectorField (sphereProductForm (Dart E))
            (fun y ↦ K p.1.1 y p.1.2.1) p.1.2.2) ∈
        closure {Y : (p : {p : ℂ × ℂ × Mₛ // p.1 ∈ d.surface}) → TangentSpace Iₛ p.1.2.2 |
          ∃ b : Λ, ArityOnly n b ∧ Y = fun p ↦
            SmoothTwoForm.hamiltonianVectorField (sphereProductForm (Dart E))
              (fun y ↦ ((D⋆ (a + b)).polygonData n X d).hamiltonianForm p.1.1 y p.1.2.1 -
                ((D⋆ a).polygonData n X d).hamiltonianForm p.1.1 y p.1.2.1) p.1.2.2}) ∧
    -- HRE-3: the same density in the (C¹) seed topology, transported through the parameter action
    (∀ (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d : PolygonDomain n)
      (K : ℂ → Mₛ → ℂ →L[ℝ] ℝ),
      (∀ v, ContMDiff (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ) ∞ (fun p : ℂ × Mₛ ↦ K p.1 p.2 v)) →
      (∀ z ∉ blockSeedFreeRegion d hn, ∀ x, K z x = 0) →
      ∃ g : C^∞⟮(𝓘(ℝ,ℂ)).prod Iₛ, OnePoint ℂ × Mₛ; 𝓘(ℝ,ℂ →L[ℝ] ℝ), ℂ →L[ℝ] ℝ⟯,
        (∀ z ∈ d.surface, ∀ x, blockSeedHamiltonian n (fun ζ y ↦ g ((ζ : OnePoint ℂ), y)) d z x =
          K z x) ∧
        ∀ U ∈ 𝓝 (V5.Native.hamiltonianSeedToC1 g), ∃ (b : Λ)
          (f : C^∞⟮(𝓘(ℝ,ℂ)).prod Iₛ, OnePoint ℂ × Mₛ; 𝓘(ℝ,ℂ →L[ℝ] ℝ), ℂ →L[ℝ] ℝ⟯),
          ArityOnly n b ∧ V5.Native.hamiltonianSeedToC1 f ∈ U ∧
          Polygon.selectedSeed E n b = (fun (ζ : ℂ) y ↦ f ((ζ : OnePoint ℂ), y)) ∧
          ∀ (z : ℂ) (x : Mₛ),
            ((D⋆ (a + b)).polygonData n X d).hamiltonianForm z x =
              ((D⋆ a).polygonData n X d).hamiltonianForm z x +
                blockSeedHamiltonian n (fun ζ y ↦ f ((ζ : OnePoint ℂ), y)) d z x) ∧
    -- HRE-4: frozen arities zero and one; the own regular family of arity one
    (∀ (a : Λ) {m : ℕ}, m < 2 → ∀ (X : Fin (m + 1) → Label) (d : PolygonDomain m),
      (D⋆ a).polygonData m X d = (Polygon.selectedBlockGeometry G φ).polygonData m X d) ∧
    (∀ X Y : Label, ∃ gap : HamiltonianChord (Polygon.selectedPair G φ X Y) (L X) (L Y) → ℝ,
      PairRegularityAcceptance (Polygon.selectedPair G φ X Y) (L₀ := L X) (L₁ := L Y) hσ (B X) (B Y)
        4 (Polygon.selectedWeight G φ) (chordFlow (Polygon.selectedPair G φ X Y) 0) gap) ∧
    -- HRE-5: the consumer predicate reduces to its genericity clause
    (∀ chosen : Λ,
      CoherentRegularityAcceptance (D⋆) chosen hσ (Polygon.Chart.selectedBranes G φ) 4
          (Polygon.selectedWeight G φ) (selectedFlow G φ) (Polygon.selectedPair G φ)
          (selectedGap G φ) (selectedActualGap G φ) Atlas Transition (fun _ ↦ J₀) ↔
        selectedRegular G φ ∈ residual Λ ∧ chosen ∈ selectedRegular G φ) := by
  refine ⟨fun n a a' h ↦ selectedGeometry_relativeExtension G φ h, ?_, ?_, ?_, ?_,
    fun a n hn X d K hK hSupport ↦ selectedGeometry_relativeDensity_seedTopology G φ a hn X d K hK
      hSupport, ?_, selectedPair_regularityAcceptance_unconditional G φ,
    selectedFamily_coherentRegularityAcceptance_iff G φ⟩
  · intro η hη n hn θ hθ
    exact blockSeed_relativeExtension (Polygon.selectedPair G φ) J₀
      (Native.Slice.Block.productStructure_compatible (Dart E)) (Polygon.selectedDegree G φ)
      (fun X Y x ↦ (Polygon.selectedPair_ends G φ X Y x).1)
      (fun X Y x ↦ (Polygon.selectedPair_ends G φ X Y x).2) η hη hn θ hθ
  · intro a n hn b hb
    exact ⟨agreeBelow_add_of_arityOnly a hb,
      fun X d z x ↦ selectedGeometry_form_add_arityOnly G φ a hn hb X d z x,
      fun X d z hz hOut x ↦ selectedGeometry_form_add_arityOnly_support G φ a hn hb X d hz hOut x⟩
  · intro n hn d
    exact ⟨isOpen_blockSeedFreeRegion d hn, blockSeedFreeRegion_nonempty d hn,
      blockSeedFreeRegion_subset_openDisc d hn⟩
  · intro a n hn X d K hK hSupport
    exact selectedGeometry_relativeDensity_vectorFields G φ a hn X d K hK hSupport
  · intro a m hm X d
    exact selectedGeometry_polygonData_lt_two G φ a hm X d

end JainFirst.Unconditional.Perturbation
