module

public import JainFirst.Unconditional.ProductModel.LocalHamiltonian
import all JainFirst.NativeInterface.V2.Application

/-!
# Step 1c of `local-product-data`: the small product Morse Hamiltonians

Manuscript (`paper/v2_simplified_main/torus_generation_route.tex`, revision 6), §4.2, proof of
Lemma 4.3 (`lem:product-raising`): *Choose the small Morse Hamiltonian with one constant chord for
each critical point and reference caps in a Weinstein neighbourhood*; Lemma 4.4
(`lem:vertex-product-hf`): the separated sum of the projective quadratic Morse functions; §4.3,
Lemma `lem:edge`: a height function on the antidiagonal, with small Hamiltonian image the graph of
its differential in a Weinstein neighbourhood.

For the literal vertex and edge branes (`Floer.V4.vertexBraneParam G φ`,
`Floer.V4.edgeBraneParam`) and their separated Morse functions (`vertexProductMorse V`,
`edgeProductMorse E`), the fixed Weinstein charts `vertexWeinsteinChart G φ`,
`edgeWeinsteinChart G φ` carry a collar and a collar profile `H₁`, fixed before any smallness,
such that for every `κ > 0` there is `ε > 0` for which every strip datum with Hamiltonian `ε H₁`

* satisfies the Hamiltonian clauses `SmallProfileHamiltonian` of the acceptance statement;
* has exactly one Hamiltonian chord for each critical tuple `V → Fin 4` (resp. `E → Fin 2`),
  the constant chord at the brane point of the critical point;
* has a constant reference cap of each chord inside `W.map '' C.inner`;

and such a strip datum with the constant structure `J = J₀` exists (`smallProfileStripData`).
These are all clauses of `LocalVertexProductData` / `LocalEdgeProductData` except the structure
clauses `CloseStructure` and `PairRegularityAcceptance` (step 2).
-/

@[expose] public noncomputable section

open Set Filter TauCeti Bundle
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ProductModel

open JainFirst.Floer JainFirst JainFirst.NativeInterface.V2

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E]

/-- The constant family `J₀` acts as `J₀` at every time. -/
theorem constJ₀_tangentEndomorphism (q : ℝ × (Dart E → UnitSphere)) :
    (ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ)) (P := ℝ)
        ((V4.potentialProductStructure (Dart E)).toContMDiff ⊤)).tangentEndomorphism q =
      (V4.potentialProductStructure (Dart E)).toEndomorphism q.2 := by
  ext v
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
  change (ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ)) (P := ℝ)
    ((V4.potentialProductStructure (Dart E)).toContMDiff ⊤)).toEndomorphism q v = _
  rw [ContMDiffAlmostComplexStructureFamily.const_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]
  rfl

/-- **The strip datum with Hamiltonian `ε H₁` and constant structure `J₀`.** -/
def smallProfileStripData (ε : ℝ) {H₁ : (Dart E → UnitSphere) → ℝ}
    (hH : ContMDiff (sphereProductModel (Dart E)) 𝓘(ℝ) ∞ H₁) :
    StripData (sphereProductForm (Dart E)) where
  hamiltonian := ⟨fun p ↦ ε * H₁ p.2, contMDiff_const.mul (hH.comp contMDiff_snd)⟩
  complexStructure := ContMDiffAlmostComplexStructureFamily.const
    ((V4.potentialProductStructure (Dart E)).toContMDiff ⊤)
  tame t x v hv := by
    rw [constJ₀_tangentEndomorphism]
    exact SmoothTwoForm.tames_iff.1
      (Native.Slice.Block.productStructure_compatible (Dart E)).tames x v hv
  invariant t x v w := by
    rw [constJ₀_tangentEndomorphism]
    exact SmoothTwoForm.invariant_iff.1
      (Native.Slice.Block.productStructure_compatible (Dart E)).invariant x v w

theorem smallProfileStripData_hamiltonian (ε : ℝ) {H₁ : (Dart E → UnitSphere) → ℝ}
    (hH : ContMDiff (sphereProductModel (Dart E)) 𝓘(ℝ) ∞ H₁) (t : ℝ)
    (x : Dart E → UnitSphere) :
    (smallProfileStripData ε hH).hamiltonian (t, x) = ε * H₁ x :=
  rfl

theorem smallProfileStripData_tangentEndomorphism (ε : ℝ) {H₁ : (Dart E → UnitSphere) → ℝ}
    (hH : ContMDiff (sphereProductModel (Dart E)) 𝓘(ℝ) ∞ H₁) (t : ℝ)
    (x : Dart E → UnitSphere) :
    (smallProfileStripData ε hH).complexStructure.tangentEndomorphism (t, x) =
      (V4.potentialProductStructure (Dart E)).toEndomorphism x :=
  constJ₀_tangentEndomorphism (t, x)

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

theorem vertexSupport_eq_range : vertexSupport G = range (V4.vertexBraneParam G φ) :=
  (graphBranes_support G φ .vertex).symm

theorem edgeSupport_eq_range (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    edgeSupport G = range (V4.edgeBraneParam (E := E)) :=
  (graphBranes_support G φ .edge).symm

/-- **Step 1c, vertex product.** The fixed Weinstein chart `vertexWeinsteinChart G φ` carries a
collar `C` and a collar profile `H₁` of the separated trine Morse function `vertexProductMorse V`
such that for every `κ > 0` there is `ε` with: a strip datum with Hamiltonian `ε H₁` and structure
`J₀` exists; and every strip datum `A` with Hamiltonian `ε H₁` satisfies the Hamiltonian clauses
`SmallProfileHamiltonian A H₁ ε κ`, has its chords from the vertex brane to itself in bijection
with the critical tuples `V → Fin 4` (each the constant chord at the brane point of the critical
point), and each chord has a reference cap inside `W.map '' C.inner`. -/
theorem vertex_smallHamiltonian :
    ∃ (C : WeinsteinCollar (vertexWeinsteinChart G φ)) (H₁ : (Dart E → UnitSphere) → ℝ),
      IsCollarProfile C (vertexProductMorse V) H₁ ∧
      ∀ κ > 0, ∃ ε : ℝ,
        (∃ A : StripData (sphereProductForm (Dart E)),
          (∀ t x, A.hamiltonian (t, x) = ε * H₁ x) ∧
          ∀ t x, A.complexStructure.tangentEndomorphism (t, x) =
            (V4.potentialProductStructure (Dart E)).toEndomorphism x) ∧
        ∀ A : StripData (sphereProductForm (Dart E)), (∀ t x, A.hamiltonian (t, x) = ε * H₁ x) →
          SmallProfileHamiltonian A H₁ ε κ ∧
          ∃ chord : (V → Fin 4) ≃ HamiltonianChord A (vertexSupport G) (vertexSupport G),
            (∀ a s, (chord a).val s = V4.vertexBraneParam G φ (vertexMorseCritical a)) ∧
            ∀ g : HamiltonianChord A (vertexSupport G) (vertexSupport G),
              ∃ c : SelfChordReferenceCap (vertexSupport G) g.val g.property.1 g.property.2.1,
                ∀ p, c.map p ∈ (vertexWeinsteinChart G φ).map '' C.inner := by
  have h : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      (vertexModel V) (V4.vertexBraneParam G φ) := V4.graphLagrangianObligation G φ .vertex
  have hf : ContMDiff (vertexModel V) 𝓘(ℝ) ∞ (vertexProductMorse V) :=
    (isMorse_vertexProductMorse (V := V)).contMDiff
  obtain ⟨C, H₁, hH, hk⟩ := exists_collarProfile_smallHamiltonian h (vertexWeinsteinChart G φ) hf
    (vertexSupport_eq_range G φ)
  refine ⟨C, H₁, hH, fun κ hκ ↦ ?_⟩
  obtain ⟨ε, -, hA⟩ := hk κ hκ
  refine ⟨ε, ⟨smallProfileStripData ε hH.1, fun t x ↦ rfl,
    fun t x ↦ smallProfileStripData_tangentEndomorphism ε hH.1 t x⟩, fun A hA' ↦ ?_⟩
  obtain ⟨hsmall, hclass, hexist, hcap⟩ := hA A hA'
  have hcrit (a : V → Fin 4) :
      modelDifferential (Im := vertexModel V) (vertexProductMorse V) (vertexMorseCritical a) = 0 := by
    have h := (criticalPoints_vertexProductMorse (V := V)).symm ▸ mem_range_self a
    exact mem_criticalPoints.1 h
  choose g hg using fun a ↦ hexist (vertexMorseCritical a) (hcrit a)
  have hinj : Function.Injective g := fun a b hab ↦ by
    have h0 := (hg a 0).symm.trans ((congrArg (fun g' ↦ g'.val 0) hab).trans (hg b 0))
    exact vertexMorseCritical_injective (V4.injective_vertexBraneParam G φ h0)
  have hsurj : Function.Surjective g := fun g' ↦ by
    obtain ⟨q, hq, hg'⟩ := hclass g'
    have hq' : q ∈ criticalPoints (vertexModel V) (vertexProductMorse V) :=
      mem_criticalPoints.2 hq
    rw [criticalPoints_vertexProductMorse] at hq'
    obtain ⟨a, rfl⟩ := hq'
    exact ⟨a, Subtype.ext (ContinuousMap.ext fun t ↦ (hg a t).trans (hg' t).symm)⟩
  exact ⟨hsmall, Equiv.ofBijective g ⟨hinj, hsurj⟩, fun a s ↦ hg a s, hcap⟩

/-- **Step 1c, edge product.** As `vertex_smallHamiltonian`, for the antidiagonal edge brane,
the separated height function `edgeProductMorse E` and the critical tuples `E → Fin 2`. -/
theorem edge_smallHamiltonian :
    ∃ (C : WeinsteinCollar (edgeWeinsteinChart G φ)) (H₁ : (Dart E → UnitSphere) → ℝ),
      IsCollarProfile C (edgeProductMorse E) H₁ ∧
      ∀ κ > 0, ∃ ε : ℝ,
        (∃ A : StripData (sphereProductForm (Dart E)),
          (∀ t x, A.hamiltonian (t, x) = ε * H₁ x) ∧
          ∀ t x, A.complexStructure.tangentEndomorphism (t, x) =
            (V4.potentialProductStructure (Dart E)).toEndomorphism x) ∧
        ∀ A : StripData (sphereProductForm (Dart E)), (∀ t x, A.hamiltonian (t, x) = ε * H₁ x) →
          SmallProfileHamiltonian A H₁ ε κ ∧
          ∃ chord : (E → Fin 2) ≃ HamiltonianChord A (edgeSupport G) (edgeSupport G),
            (∀ b s, (chord b).val s = V4.edgeBraneParam (edgeMorseCritical b)) ∧
            ∀ g : HamiltonianChord A (edgeSupport G) (edgeSupport G),
              ∃ c : SelfChordReferenceCap (edgeSupport G) g.val g.property.1 g.property.2.1,
                ∀ p, c.map p ∈ (edgeWeinsteinChart G φ).map '' C.inner := by
  have h : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      (edgeModel E) (V4.edgeBraneParam (E := E)) := V4.graphLagrangianObligation G φ .edge
  have hf : ContMDiff (edgeModel E) 𝓘(ℝ) ∞ (edgeProductMorse E) :=
    (isMorse_edgeProductMorse (E := E)).contMDiff
  obtain ⟨C, H₁, hH, hk⟩ := exists_collarProfile_smallHamiltonian h (edgeWeinsteinChart G φ) hf
    (edgeSupport_eq_range G φ)
  refine ⟨C, H₁, hH, fun κ hκ ↦ ?_⟩
  obtain ⟨ε, -, hA⟩ := hk κ hκ
  refine ⟨ε, ⟨smallProfileStripData ε hH.1, fun t x ↦ rfl,
    fun t x ↦ smallProfileStripData_tangentEndomorphism ε hH.1 t x⟩, fun A hA' ↦ ?_⟩
  obtain ⟨hsmall, hclass, hexist, hcap⟩ := hA A hA'
  have hcrit (b : E → Fin 2) :
      modelDifferential (Im := edgeModel E) (edgeProductMorse E) (edgeMorseCritical b) = 0 := by
    have h := (criticalPoints_edgeProductMorse (E := E)).symm ▸ mem_range_self b
    exact mem_criticalPoints.1 h
  choose g hg using fun b ↦ hexist (edgeMorseCritical b) (hcrit b)
  have hinj : Function.Injective g := fun a b hab ↦ by
    have h0 := (hg a 0).symm.trans ((congrArg (fun g' ↦ g'.val 0) hab).trans (hg b 0))
    exact edgeMorseCritical_injective (V4.injective_edgeBraneParam h0)
  have hsurj : Function.Surjective g := fun g' ↦ by
    obtain ⟨q, hq, hg'⟩ := hclass g'
    have hq' : q ∈ criticalPoints (edgeModel E) (edgeProductMorse E) :=
      mem_criticalPoints.2 hq
    rw [criticalPoints_edgeProductMorse] at hq'
    obtain ⟨b, rfl⟩ := hq'
    exact ⟨b, Subtype.ext (ContinuousMap.ext fun t ↦ (hg b t).trans (hg' t).symm)⟩
  exact ⟨hsmall, Equiv.ofBijective g ⟨hinj, hsurj⟩, fun b s ↦ hg b s, hcap⟩

end JainFirst.Unconditional.ProductModel
