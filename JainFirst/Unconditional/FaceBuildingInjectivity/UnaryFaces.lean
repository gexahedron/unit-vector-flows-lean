module

public import JainFirst.Unconditional.FaceBuildingInjectivity.Faces
public import JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Unconditional.NativeStripConvergence.FaceBuilding
import all JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.NativeInterface.V2.Rigid

/-!
# Broken pairs of a unary strip space: middle chord and rigid orbit pair

Blueprint action `face-list--face-building-injectivity`.

Every positive face of a unary fibre `![a, b]` is the published `NativeStripConvergence.unaryFace mid p q`
(`exists_unaryFace`): middle chord `mid`, inner rigid orbit `p : input → mid`, outer rigid orbit
`q : mid → output`; for a pair-level member `(mid, q₀, q₁)` of the complete carriers it is
`isolatedFace hData d hLa hLb mid q₀ q₁` (isolated strip classes `q₀ : mid → output`,
`q₁ : input → mid`, read through the published homeomorphism `unaryConfigurationModuliHomeomorph`).

* `unaryFaceBuilding_injective`: two such faces with the same full building have the same middle chord
  and the same pair of rigid orbits;
* `isolatedFaceBuilding_injective`: two pair-level carrier members with the same full building are
  equal (same middle chord and the same two isolated strip classes).
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FaceBuildingInjectivity

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Floer.SplitProduct (IsolatedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  {a b : O} {input output : D.Generators a b}

/-- The published unary positive face of a middle chord with its inner and outer rigid orbits. -/
def unaryFaceOf
    (t : Σ mid : D.Generators a b, D.Rigid ![a, b] (unaryInputs D a b input) mid ×
      D.Rigid ![a, b] (unaryInputs D a b mid) output) :
    Floer.V2.PositiveBroken D ![a, b] (unaryInputs D a b input) output :=
  unaryFace t.1 t.2.1 t.2.2

/-- The unary positive face determines its middle chord and its two rigid orbits. -/
theorem unaryFaceOf_injective : Injective (unaryFaceOf D (input := input) (output := output)) := by
  rintro ⟨mid, p, q⟩ ⟨mid', p', q'⟩ h
  unfold unaryFaceOf unaryFace at h
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨hp, hq⟩ := h
  have hp' := congrArg (rigidTransport (unaryBlock_innerPath a b) (unaryBlock_innerTuple_heq input)
    HEq.rfl) hp
  have hq' := congrArg (rigidTransport (unaryBlock_outerPath a b)
    (unaryBlock_replaceTuple_heq input mid) (unaryBlock_outerOutput_heq output)) hq
  rw [rigidTransport_rigidTransport, rigidTransport_rigidTransport] at hp' hq'
  rw [hp', hq']

/-- **Broken pairs of a unary fibre with the same full building have the same middle chord and the
same inner and outer rigid orbits.** -/
theorem unaryFaceBuilding_injective (hU : UnaryComponentStable D J) :
    Injective (fun t : Σ mid : D.Generators a b, D.Rigid ![a, b] (unaryInputs D a b input) mid ×
        D.Rigid ![a, b] (unaryInputs D a b mid) output ↦
      positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFaceOf D t)) :=
  fun _ _ h ↦ unaryFaceOf_injective D (positiveFaceBuilding_injective D J _ _ _ hU h)

variable {D}
variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
  ⟨UnaryStrip.polygonData (D.pairData a b) d,
    explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)

/-- The rigid native point of an isolated strip class determines the class. -/
theorem rigidOfIsolated_injective (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {x y : D.Generators a b} :
    Injective (rigidOfIsolated hData d hLa hLb : IsolatedStrip x y → D.Rigid ![a, b] _ y) := by
  intro q q' h
  have h' := congrArg (fun r ↦ unaryConfigurationModuliHomeomorph D a b x y hData d hLa hLb
    (rigidPoint D _ _ _ r)) h
  simp only [homeomorph_rigidOfIsolated] at h'
  exact Subtype.ext h'

/-- **Pair-level carrier members with the same full building are equal**: same middle chord and the
same isolated strip classes on the output side (`q₀ : mid → output`) and on the input side
(`q₁ : input → mid`). -/
theorem isolatedFaceBuilding_injective (hU : UnaryComponentStable D J) (d : PolygonDomain 1)
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b)) :
    Injective (fun t : Σ mid : D.Generators a b, IsolatedStrip mid output × IsolatedStrip input mid ↦
      positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU
        (isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2)) := by
  rintro ⟨mid, q₀, q₁⟩ ⟨mid', q₀', q₁'⟩ h
  have hf := positiveFaceBuilding_injective D J _ _ _ hU h
  have hf' : unaryFaceOf D
      ⟨mid, rigidOfIsolated hData d hLa hLb q₁, rigidOfIsolated hData d hLa hLb q₀⟩ =
      unaryFaceOf D
        ⟨mid', rigidOfIsolated hData d hLa hLb q₁', rigidOfIsolated hData d hLa hLb q₀'⟩ := hf
  have h' := unaryFaceOf_injective D hf'
  simp only [Sigma.mk.inj_iff] at h'
  obtain ⟨rfl, h'⟩ := h'
  simp only [heq_eq_eq, Prod.mk.injEq] at h'
  obtain ⟨h1, h0⟩ := h'
  rw [rigidOfIsolated_injective hData d hLa hLb h1, rigidOfIsolated_injective hData d hLa hLb h0]

end JainFirst.Unconditional.FaceBuildingInjectivity
