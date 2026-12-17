module

public import JainFirst.Pairwise.GraphBaseCoefficientProduct
public import JainFirst.Floer.SignedSquareRepeatedLabel
public import JainFirst.Pairwise.NativeCoefficientStrips

/-! Assemble the literal compactified native vertex strips in graph coordinates.
The resulting square and its integral class require no Floer regularity. Whenever
this square is the map of a graph Floer strip, it is its actual polygon class. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical TauCeti Set
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights NativeTrineWeights

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 300000

local notation "Square" => ChordInterval × ChordInterval

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Assemble the three native sphere coordinates at each actual graph vertex. -/
def vertexAmbientAssembly (p : V → TrineProduct) (d : Dart E) : UnitSphere :=
  trineSphereProjection ((φ (G.vertex d)).symm ⟨d,rfl⟩) (p (G.vertex d))

/-- Assembly is the inverse of reading a numbered dart. -/
theorem vertexAmbientAssembly_numbered (p : V → TrineProduct) (v : V) (i : Fin 3) :
    vertexAmbientAssembly G φ p (φ v i).val = trineSphereProjection i (p v) := by
  have key : ∀ (w : V) (_ : w = v) (hw : G.vertex (φ v i).val = w),
      trineSphereProjection ((φ w).symm ⟨(φ v i).val,hw⟩) (p w) =
        trineSphereProjection i (p v) := by
    rintro w rfl hw
    change trineSphereProjection ((φ w).symm (φ w i)) (p w) = _
    rw [Equiv.symm_apply_apply]
  exact key _ (φ v i).property rfl

/-- Each actual vertex projection recovers its whole native three-sphere factor. -/
theorem vertexProjection_ambientAssembly (p : V → TrineProduct) (v : V) :
    vertexProjection G φ v (vertexAmbientAssembly G φ p) = p v := by
  change (vertexAmbientAssembly G φ p (φ v 0).val,
    vertexAmbientAssembly G φ p (φ v 1).val,
    vertexAmbientAssembly G φ p (φ v 2).val) = p v
  rw [vertexAmbientAssembly_numbered, vertexAmbientAssembly_numbered,
    vertexAmbientAssembly_numbered]
  rfl

/-- Native trine boundary values assemble into the actual graph vertex constraint. -/
theorem vertexAmbientAssembly_lower (p : V → TrineProduct)
    (hp : ∀ v, p v ∈ nativeLabels false) :
    vertexAmbientAssembly G φ p ∈ G.vertexConstraint :=
  vertexAssembly_mem G φ (fun v ↦ ⟨p v,hp v⟩)

/-- Native equator boundary values assemble into the actual empty graph stage. -/
theorem vertexAmbientAssembly_upper (p : V → TrineProduct)
    (hp : ∀ v, p v ∈ nativeLabels true) :
    vertexAmbientAssembly G φ p ∈ edgeStage (∅ : Finset E) := by
  intro e
  simp only [Finset.notMem_empty, ite_false]
  intro b
  exact hp (G.vertex (e,b)) ((φ (G.vertex (e,b))).symm ⟨(e,b),rfl⟩)

/-- The actual graph square obtained by assembling native compactified squares. -/
def assembledVertexSquare (F : V → C(Square,TrineProduct)) : C(Square,Ambient E) :=
  ⟨fun q ↦ vertexAmbientAssembly G φ (fun v ↦ F v q),
    continuous_pi fun d ↦ (trineSphereProjection _).continuous.comp
      (F (G.vertex d)).continuous⟩

/-- Projection of the assembled square is the original compactified factor map. -/
theorem vertexProjection_assembledSquare (F : V → C(Square,TrineProduct)) (v : V) :
    (vertexProjection G φ v).comp (assembledVertexSquare G φ F) = F v := by
  apply ContinuousMap.ext
  intro q
  exact vertexProjection_ambientAssembly G φ (fun v ↦ F v q) v

/-- The actual signed class of an assembled square, with both graph labels retained. -/
def assembledSquareClass (F : V → C(Square,TrineProduct))
    (h₀ : ∀ v s, F v (s,0) ∈ nativeLabels false)
    (h₁ : ∀ v s, F v (s,1) ∈ nativeLabels true) :
    PolygonClass (TopCat.of (Ambient E)) (baseLabels G) :=
  signedSquareClass (baseLabels G) false true (assembledVertexSquare G φ F)
    (fun s ↦ vertexAmbientAssembly_lower G φ (fun v ↦ F v (s,0)) (fun v ↦ h₀ v s))
    (fun s ↦ vertexAmbientAssembly_upper G φ (fun v ↦ F v (s,1)) (fun v ↦ h₁ v s))

/-- The assembled graph class projects to the literal signed factor square. -/
theorem baseClassProjection_assembledSquareClass (F : V → C(Square,TrineProduct))
    (h₀ : ∀ v s, F v (s,0) ∈ nativeLabels false)
    (h₁ : ∀ v s, F v (s,1) ∈ nativeLabels true) (v : V) :
    baseClassProjection G φ v (assembledSquareClass G φ F h₀ h₁) =
      signedSquareClass nativeLabels false true (F v) (h₀ v) (h₁ v) := by
  rw [baseClassProjection, assembledSquareClass, signedSquareClass_map]
  congr 1
  exact vertexProjection_assembledSquare G φ F v

variable {D : V → StripData trineProductForm}
    {x y : ∀ v, HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)}

/-- The integral graph class of a family of actual native finite-energy strips. -/
def assembledStripClass (u : ∀ v, Strip (D v) (x v) (y v)) :
    PolygonClass (TopCat.of (Ambient E)) (baseLabels G) :=
  assembledSquareClass G φ (fun v ↦ (u v).map)
    (fun v ↦ (u v).atLower) (fun v ↦ (u v).atUpper)

/-- Every factor of the assembled class is the actual class of the native strip. -/
theorem baseClassProjection_assembledStripClass (u : ∀ v, Strip (D v) (x v) (y v)) (v : V) :
    baseClassProjection G φ v (assembledStripClass G φ u) = (u v).polygonClass := by
  rw [assembledStripClass, baseClassProjection_assembledSquareClass,
    (u v).polygonClass_eq_signedSquareClass]
  rfl

/-- Families with identical actual factor chords have identical complete graph end chains. -/
theorem assembledStripClass_boundary_eq (u w : ∀ v, Strip (D v) (x v) (y v)) :
    PolygonClass.boundary (X := TopCat.of (Ambient E)) (baseLabels G)
      (assembledStripClass G φ u) =
    PolygonClass.boundary (X := TopCat.of (Ambient E)) (baseLabels G)
      (assembledStripClass G φ w) := by
  apply signedSquareClass_boundary_eq_of_ends
  · intro t
    change vertexAmbientAssembly G φ (fun v ↦ (u v).map (0,t)) =
      vertexAmbientAssembly G φ (fun v ↦ (w v).map (0,t))
    apply congrArg (vertexAmbientAssembly G φ)
    funext v
    exact ((u v).atOutput t).trans ((w v).atOutput t).symm
  · intro t
    change vertexAmbientAssembly G φ (fun v ↦ (u v).map (1,t)) =
      vertexAmbientAssembly G φ (fun v ↦ (w v).map (1,t))
    apply congrArg (vertexAmbientAssembly G φ)
    funext v
    exact ((u v).atInput t).trans ((w v).atInput t).symm

variable {K : Type} [Field K]

/-- Specialize the common graph character on the literal assembled square. -/
def assembledStripWeight (f : E → Kˣ) (u : ∀ v, Strip (D v) (x v) (y v)) : Kˣ :=
  (baseEvaluation G φ f (assembledStripClass G φ u)).toMul

/-- The product evaluation of an assembled strip family is its native factor product. -/
theorem vertexProductEvaluation_assembledStripClass (f : E → Kˣ)
    (u : ∀ v, Strip (D v) (x v) (y v)) :
    (vertexProductEvaluation G φ f (assembledStripClass G φ u)).toMul =
      ∏ v, nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (u v) := by
  rw [vertexProductEvaluation_apply]
  apply Finset.prod_congr rfl
  intro v _
  rw [baseClassProjection_assembledStripClass]
  rfl

/-- The ratio between the common graph weight and the product weight depends
only on the actual chord ends, without choosing any reference classes. -/
theorem assembledStripWeight_ratio (f : E → Kˣ)
    (u w : ∀ v, Strip (D v) (x v) (y v)) :
    assembledStripWeight G φ f u /
        (∏ v, nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (u v)) =
      assembledStripWeight G φ f w /
        (∏ v, nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (w v)) := by
  have h := congrArg Additive.toMul
    (baseEvaluation_vertexProduct_same_boundary G φ f
      (assembledStripClass G φ u) (assembledStripClass G φ w)
      (assembledStripClass_boundary_eq G φ u w))
  change assembledStripWeight G φ f u /
      (vertexProductEvaluation G φ f (assembledStripClass G φ u)).toMul =
    assembledStripWeight G φ f w /
      (vertexProductEvaluation G φ f (assembledStripClass G φ w)).toMul at h
  simpa only [vertexProductEvaluation_assembledStripClass] using h

/-- If the literal assembled square is an actual graph Floer strip, its
coefficient is exactly the common graph evaluation already used above. -/
theorem stageStripWeight_eq_assembled (f : E → Kˣ)
    {P : StripData (sphereProductForm (Dart E))}
    {a b : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))}
    (u : Strip P a b) (w : ∀ v, Strip (D v) (x v) (y v))
    (hmap : u.map = assembledVertexSquare G φ (fun v ↦ (w v).map)) :
    stageStripWeight G φ f u = assembledStripWeight G φ f w := by
  have hc : u.polygonClass = assembledStripClass G φ w := by
    rw [u.polygonClass_eq_signedSquareClass]
    unfold assembledStripClass assembledSquareClass
    congr 1
  change stripWeight f (stageExponent G φ ∅ u.polygonClass) =
    stripWeight f (stageExponent G φ ∅ (assembledStripClass G φ w))
  rw [hc]

/-- The canonical stage count assigns that same coefficient to every actual
isolated representative whose map is the assembled square. -/
theorem canonicalStageCounts_weight_assembled
    {P : StripData (sphereProductForm (Dart E))}
    (chords : Fintype (HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))))
    (rigid : ∀ a b : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E)),
      Fintype (IsolatedStrip a b))
    {a b : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))}
    (f : E → Kˣ) (u : {u : Strip P a b // u.Nonstationary})
    (hu : IsOpen ({Quotient.mk (stripTranslation a b) u} : Set (StripModuli a b)))
    (w : ∀ v, Strip (D v) (x v) (y v))
    (hmap : u.val.map = assembledVertexSquare G φ (fun v ↦ (w v).map)) :
    stripWeight f ((canonicalStageCounts G φ ∅ P chords rigid).exponent
      ⟨Quotient.mk (stripTranslation a b) u,hu⟩) =
      assembledStripWeight G φ f w := by
  rw [canonicalStageCounts_exponent_mk]
  exact stageStripWeight_eq_assembled G φ f u.val w hmap

end JainFirst.Pairwise.GraphCoefficients
