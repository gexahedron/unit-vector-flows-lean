module

public import JainFirst.Floer.V4.Cards.Generators
public import JainFirst.TrineLagrangian
public import JainFirst.EquatorRelativeArea
public import JainFirst.CliffordSmithBridge
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
import all JainFirst.EquatorRelativeArea
import all JainFirst.CliffordSmithBridge

/-!
# Compact smooth parametrizations of the graph branes

The vertex parameter space is one actual regular-level trine per vertex. The edge
parameter space is one sphere per edge, and the Clifford parameter space is one circle
per dart. Their maps into the same dart-sphere product are smooth topological embeddings
with exactly the supports used by the generator cards as ranges. The empty graph is
included. An enumeration of the three incident darts is the only vertex input.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The individual sphere coordinates of the compact regular-level trine. -/
def trineLevelCoordinate (p : TrineLevel) (i : Fin 3) : UnitSphere :=
  ![p.val.1, p.val.2.1, p.val.2.2] i

/-- Each coordinate of the actual trine inclusion is smooth. -/
theorem contMDiff_trineLevelCoordinate (i : Fin 3) :
    ContMDiff Iₜ (𝓡 2) ∞ (fun p : TrineLevel ↦ trineLevelCoordinate p i) := by
  have h : ContMDiff Iₜ I₃ ∞ (Subtype.val : TrineLevel → TrineProduct) :=
    isLagrangianEmbedding_trineLevel.isImmersion.contMDiff
  fin_cases i
  · exact contMDiff_fst.comp h
  · exact (contMDiff_fst.comp contMDiff_snd).comp h
  · exact (contMDiff_snd.comp contMDiff_snd).comp h

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Regroup the actual darts into their enumerated vertex factors. -/
@[expose] def vertexDartEquiv : V × Fin 3 ≃ Dart E :=
  (Equiv.sigmaEquivProd V (Fin 3)).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv G.vertex))

omit [Fintype V] [Fintype E] in
/-- Regrouping sends an enumerated position to that very incident dart. -/
@[simp] theorem vertexDartEquiv_apply (v : V) (i : Fin 3) :
    vertexDartEquiv G φ (v, i) = (φ v i).val := rfl

/-- Inclusion of the product of actual compact trine levels into the dart spheres. -/
def vertexBraneParam (p : V → TrineLevel) (d : Dart E) : UnitSphere :=
  trineLevelCoordinate (p ((vertexDartEquiv G φ).symm d).1)
    ((vertexDartEquiv G φ).symm d).2

omit [Fintype V] [Fintype E] in
/-- Reading an enumerated incident dart recovers the corresponding trine coordinate. -/
@[simp] theorem vertexBraneParam_apply (p : V → TrineLevel) (v : V) (i : Fin 3) :
    vertexBraneParam G φ p (φ v i).val = trineLevelCoordinate (p v) i := by
  change vertexBraneParam G φ p (vertexDartEquiv G φ (v, i)) = _
  simp only [vertexBraneParam, Equiv.symm_apply_apply]

/-- The actual vertex parametrization is smooth in the product regular-level atlas. -/
theorem contMDiff_vertexBraneParam :
    ContMDiff (ModelWithCorners.pi fun _ : V ↦ Iₜ) (sphereProductModel (Dart E)) ∞
      (vertexBraneParam G φ) := by
  apply contMDiff_pi_iff.2
  intro d
  exact (contMDiff_trineLevelCoordinate _).comp contMDiff_apply

omit [Fintype V] [Fintype E] in
/-- The vertex parametrization is injective, including for an empty vertex set. -/
theorem injective_vertexBraneParam : Injective (vertexBraneParam G φ) := by
  intro p q h
  funext v
  apply Subtype.ext
  apply Prod.ext
  · simpa only [vertexBraneParam_apply, trineLevelCoordinate, Matrix.cons_val_zero] using
      congrFun h (φ v 0).val
  · apply Prod.ext
    · simpa [trineLevelCoordinate] using congrFun h (φ v 1).val
    · simpa [trineLevelCoordinate] using congrFun h (φ v 2).val

omit [Fintype V] in
/-- The range is precisely the graph's vertex constraint, with no support replacement. -/
theorem range_vertexBraneParam : range (vertexBraneParam G φ) = G.vertexConstraint := by
  ext u
  rw [G.mem_vertexConstraint_iff_trine φ u]
  constructor
  · rintro ⟨p, rfl⟩ v
    simpa only [vertexBraneParam_apply, trineLevelCoordinate] using
      (trineMomentCoordinates_eq_zero_iff_mem_trine (p v).val).mp (p v).property
  · intro hu
    let p : V → TrineLevel := fun v ↦
      ⟨(u (φ v 0).val, u (φ v 1).val, u (φ v 2).val),
        (trineMomentCoordinates_eq_zero_iff_mem_trine _).mpr (by
          convert hu v using 1
          funext i
          fin_cases i <;> rfl)⟩
    refine ⟨p, ?_⟩
    funext d
    obtain ⟨⟨v, i⟩, rfl⟩ := (vertexDartEquiv G φ).surjective d
    rw [vertexDartEquiv_apply, vertexBraneParam_apply]
    fin_cases i <;> rfl

/-- Compactness of the actual source and injectivity give an embedded vertex support. -/
theorem isEmbedding_vertexBraneParam : Topology.IsEmbedding (vertexBraneParam G φ) :=
  (contMDiff_vertexBraneParam G φ).continuous.isClosedEmbedding
    (injective_vertexBraneParam G φ) |>.isEmbedding

/-- The image of the vertex parametrization is compact. -/
theorem isCompact_range_vertexBraneParam : IsCompact (range (vertexBraneParam G φ)) :=
  isCompact_range (contMDiff_vertexBraneParam G φ).continuous

omit [Fintype V] in
/-- Every cubic graph admits the enumerations used by the smooth parametrization. -/
theorem exists_vertexDartEnumeration (hc : G.Cubic) :
    Nonempty (∀ v, Fin 3 ≃ G.Incident v) := by
  classical
  exact ⟨fun v ↦ (Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card.symm.trans (hc v))).symm⟩

omit [Fintype V] in
/-- Inclusion of the product of edge spheres as the actual antidiagonals. -/
def edgeBraneParam (p : E → UnitSphere) (d : Dart E) : UnitSphere :=
  if d.2 then -p d.1 else p d.1

omit [Fintype V] in
/-- The edge parametrization is smooth in the product sphere atlas. -/
theorem contMDiff_edgeBraneParam :
    ContMDiff (sphereProductModel E) (sphereProductModel (Dart E)) ∞
      (edgeBraneParam (E := E)) := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
  apply contMDiff_pi_iff.2
  rintro ⟨e, b⟩
  cases b
  · exact contMDiff_apply
  · exact contMDiff_neg_sphere.comp contMDiff_apply

omit [Fintype V] [Fintype E] in
/-- The tail dart recovers each edge parameter. -/
theorem injective_edgeBraneParam : Injective (edgeBraneParam (E := E)) := by
  intro p q h
  funext e
  exact congrFun h (e, false)

omit [Fintype V] [Fintype E] in
/-- The range is exactly the antidiagonal constraint in the frozen graph construction. -/
theorem range_edgeBraneParam : range (edgeBraneParam (E := E)) = Graph.edgeConstraint E := by
  ext u
  constructor
  · rintro ⟨p, rfl⟩ e
    rfl
  · intro hu
    refine ⟨fun e ↦ u (e, false), ?_⟩
    funext ⟨e, b⟩
    cases b
    · rfl
    · exact Subtype.ext (hu e).symm

omit [Fintype V] in
/-- The actual edge support is embedded by its compact sphere-product parameters. -/
theorem isEmbedding_edgeBraneParam : Topology.IsEmbedding (edgeBraneParam (E := E)) :=
  contMDiff_edgeBraneParam.continuous.isClosedEmbedding injective_edgeBraneParam |>.isEmbedding

/-- The round equator inclusion, reusing the existing smooth circle map. -/
def equatorBraneParam : Circle → UnitSphere := roundCircleInclusion

/-- The circle parameter is smooth in the round sphere atlas. -/
theorem contMDiff_equatorBraneParam : ContMDiff (𝓡 1) (𝓡 2) ∞ equatorBraneParam :=
  smooth_roundCircleInclusion

/-- The round circle parameter is an embedding. -/
theorem isEmbedding_equatorBraneParam : Topology.IsEmbedding equatorBraneParam :=
  embedding_roundCircleInclusion

/-- The smooth circle map has exactly the round equator as range. -/
theorem range_equatorBraneParam :
    range equatorBraneParam = {x : UnitSphere | (x : Vec3) 2 = 0} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mp ⟨w, rfl⟩
  · intro hx
    have h := (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero
      (OnePoint.homeomorphSphere.symm x)).mpr (by simpa using hx)
    obtain ⟨w, hw⟩ := h
    exact ⟨w, (congrArg OnePoint.homeomorphSphere hw).trans
      (OnePoint.homeomorphSphere.apply_symm_apply x)⟩

variable {D : Type} [Fintype D]

/-- Product of the actual circle embeddings, one circle for each sphere factor. -/
def torusBraneParam (p : D → Circle) (d : D) : UnitSphere := equatorBraneParam (p d)

/-- The Clifford parametrization is smooth in its product circle atlas. -/
theorem contMDiff_torusBraneParam :
    ContMDiff (ModelWithCorners.pi fun _ : D ↦ 𝓡 1) (sphereProductModel D) ∞
      (torusBraneParam (D := D)) :=
  contMDiff_pi_iff.2 fun _ ↦ contMDiff_equatorBraneParam.comp contMDiff_apply

omit [Fintype D] in
/-- Circle parameters are uniquely recovered from their round equator values. -/
theorem injective_torusBraneParam : Injective (torusBraneParam (D := D)) := by
  intro p q h
  funext d
  exact isEmbedding_equatorBraneParam.injective (congrFun h d)

omit [Fintype D] in
/-- The Clifford range is the exact support used by the graph's torus label. -/
theorem range_torusBraneParam : range (torusBraneParam (D := D)) = cliffordTorus D := by
  ext u
  constructor
  · rintro ⟨p, rfl⟩ d
    exact (Set.ext_iff.mp range_equatorBraneParam _).mp ⟨p d, rfl⟩
  · intro hu
    have h (d : D) : ∃ w, equatorBraneParam w = u d :=
      (Set.ext_iff.mp range_equatorBraneParam _).mpr (hu d)
    choose p hp using h
    exact ⟨p, funext hp⟩

/-- Compact circle-product parameters embed onto the actual Clifford torus. -/
theorem isEmbedding_torusBraneParam : Topology.IsEmbedding (torusBraneParam (D := D)) :=
  contMDiff_torusBraneParam.continuous.isClosedEmbedding injective_torusBraneParam |>.isEmbedding

end JainFirst.Floer.V4
