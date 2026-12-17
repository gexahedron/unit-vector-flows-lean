module

public import JainFirst.Pairwise.EdgeStageCore
public import JainFirst.Pairwise.IntegralCoefficientAssembly
import all JainFirst.Pairwise.NativeCoefficientTopology

/-! The actual vertex and intermediate edge-stage constraints are path connected.
Consequently their actual relative first homology groups vanish. The proofs use
explicit parametrizations of the graph carriers, not abstract product certificates. -/

@[expose] public noncomputable section

open Classical

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open NativeTorusWeights NativeTrineWeights SphereCylinder
local notation "Zₘ" => ModuleCat.of ℤ ℤ

abbrev Ambient (E : Type) := Dart E → UnitSphere

abbrev vertexPair {V E : Type} [Fintype E] (G : Graph V E) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Ambient E)) G.vertexConstraint

abbrev stagePair {E : Type} (s : Finset E) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Ambient E)) (edgeStage s)

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Read the three actual native sphere coordinates at one graph vertex. -/
def vertexProjection (v : V) : C(Ambient E, TrineProduct) :=
  (ContinuousMap.eval (φ v 0).val).prodMk
    ((ContinuousMap.eval (φ v 1).val).prodMk (ContinuousMap.eval (φ v 2).val))

omit [Fintype E] in
theorem vertexProjection_coordinate (v : V) (i : Fin 3) :
    (trineSphereProjection i).comp (vertexProjection G φ v) =
      ContinuousMap.eval (φ v i).val := by
  fin_cases i <;> rfl

theorem vertexProjection_mem (v : V) (x : Ambient E) (hx : x ∈ G.vertexConstraint) :
    trineMomentCoordinates (vertexProjection G φ v x) = 0 := by
  apply (trineMomentCoordinates_eq_zero_iff_mem_trine _).2
  have h := (G.mem_vertexConstraint_iff_trine φ x).1 hx v
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- The projection is a map of the actual graph vertex pair to the actual trine pair. -/
def vertexPairProjection (v : V) : vertexPair G ⟶ trinePair :=
  TopPair.ofSubsetMap (TopCat.ofHom (vertexProjection G φ v))
    (fun x hx ↦ vertexProjection_mem G φ v x hx)

/-- Assemble one actual native trine at each vertex into its graph dart coordinates. -/
def vertexAssembly (p : V → TrineLevel) (d : Dart E) : UnitSphere :=
  trineSphereProjection ((φ (G.vertex d)).symm ⟨d, rfl⟩) (p (G.vertex d)).val

omit [Fintype E] in
theorem vertexAssembly_numbered (p : V → TrineLevel) (v : V) (i : Fin 3) :
    vertexAssembly G φ p (φ v i).val = trineSphereProjection i (p v).val := by
  have key : ∀ (w : V) (_ : w = v) (h : G.vertex (φ v i).val = w),
      trineSphereProjection ((φ w).symm ⟨(φ v i).val,h⟩) (p w).val =
        trineSphereProjection i (p v).val := by
    rintro w rfl h
    change trineSphereProjection ((φ w).symm (φ w i)) (p w).val = _
    rw [Equiv.symm_apply_apply]
  exact key _ (φ v i).property rfl


omit [Fintype E] in
theorem continuous_vertexAssembly : Continuous (vertexAssembly G φ) := by
  apply continuous_pi
  intro d
  exact (trineSphereProjection _).continuous.comp
    (continuous_subtype_val.comp (continuous_apply (G.vertex d)))

theorem vertexAssembly_mem (p : V → TrineLevel) :
    vertexAssembly G φ p ∈ G.vertexConstraint := by
  apply (G.mem_vertexConstraint_iff_trine φ _).2
  intro v
  simp_rw [vertexAssembly_numbered]
  exact (trineMomentCoordinates_eq_zero_iff_mem_trine (p v).val).1 (p v).property

/-- A continuous parametrization onto the actual vertex constraint. -/
def vertexParam : C(V → TrineLevel, G.vertexConstraint) :=
  ⟨fun p ↦ ⟨vertexAssembly G φ p, vertexAssembly_mem G φ p⟩,
    (continuous_vertexAssembly G φ).subtype_mk _⟩

theorem vertexParam_surjective : Function.Surjective (vertexParam G φ) := by
  intro x
  let p : V → TrineLevel := fun v ↦
    ⟨vertexProjection G φ v x.val, vertexProjection_mem G φ v x.val x.property⟩
  refine ⟨p, Subtype.ext ?_⟩
  funext d
  let v := G.vertex d
  let i := (φ v).symm ⟨d, rfl⟩
  have hd : (φ v i).val = d := congrArg Subtype.val ((φ v).apply_symm_apply ⟨d, rfl⟩)
  change vertexAssembly G φ p d = x.val d
  rw [← hd, vertexAssembly_numbered]
  change ((trineSphereProjection i).comp (vertexProjection G φ v)) x.val = _
  rw [vertexProjection_coordinate]
  rfl

include φ in
theorem vertex_pathConnected : PathConnectedSpace G.vertexConstraint := by
  let : PathConnectedSpace TrineLevel := nativeTrine_pathConnected
  exact (vertexParam_surjective G φ).pathConnectedSpace (vertexParam G φ).continuous

omit [Fintype E] in
/-- The actual two sphere coordinates of one stage edge. -/
def stageCoordinate (s : Finset E) (e : E) (p : UnitSphere × Circle × Circle)
    (b : Bool) : UnitSphere :=
  if e ∈ s then if b then -p.1 else p.1
  else point zeroHeight (if b then p.2.2 else p.2.1)

omit [Fintype E] in
theorem continuous_stageCoordinate (s : Finset E) (e : E) (b : Bool) :
    Continuous (fun p ↦ stageCoordinate s e p b) := by
  classical
  by_cases he : e ∈ s <;> cases b <;>
    simp only [stageCoordinate, he, ite_true, ite_false, Bool.false_eq_true] <;>
    first | fun_prop | exact continuous_equatorPoint.comp continuous_snd.fst |
      exact continuous_equatorPoint.comp continuous_snd.snd

omit [Fintype E] in
/-- Assemble the actual coordinates of every intermediate edge carrier. -/
def stageAssembly (s : Finset E) (p : E → UnitSphere × Circle × Circle) : Ambient E :=
  fun d ↦ stageCoordinate s d.1 (p d.1) d.2

omit [Fintype E] in
theorem stageAssembly_mem (s : Finset E) (p : E → UnitSphere × Circle × Circle) :
    stageAssembly s p ∈ edgeStage s := by
  intro e
  by_cases he : e ∈ s
  · simp only [he, ite_true, stageAssembly, stageCoordinate, Bool.false_eq_true, ite_false]
    exact coe_neg_sphere _
  · simp only [he, ite_false, stageAssembly, stageCoordinate]
    intro b
    cases b <;> rfl

omit [Fintype E] in
theorem continuous_stageAssembly (s : Finset E) : Continuous (stageAssembly s) := by
  exact continuous_pi fun d : Dart E ↦ (continuous_stageCoordinate s d.1 d.2).comp
    (continuous_apply d.1)

omit [Fintype E] in
/-- All intermediate stage carriers have an explicit common parameter space. -/
def stageParam (s : Finset E) : C(E → UnitSphere × Circle × Circle, edgeStage s) :=
  ⟨fun p ↦ ⟨stageAssembly s p, stageAssembly_mem s p⟩,
    (continuous_stageAssembly s).subtype_mk _⟩

omit [Fintype E] in
theorem stageParam_surjective (s : Finset E) : Function.Surjective (stageParam s) := by
  classical
  intro x
  have hpoint (e : E) : ∃ p : UnitSphere × Circle × Circle,
      ∀ b, stageCoordinate s e p b = x.val (e,b) := by
    by_cases he : e ∈ s
    · refine ⟨(x.val (e,false),1,1), ?_⟩
      intro b
      cases b
      · simp [stageCoordinate, he]
      · apply Subtype.ext
        have hx : (x.val (e,true) : Vec3) = -(x.val (e,false) : Vec3) := by
          simpa [he] using x.property e
        simpa [stageCoordinate, he, coe_neg_sphere] using hx.symm
    · have hx : ∀ b, (x.val (e,b) : Vec3) 2 = 0 := by simpa [he] using x.property e
      obtain ⟨a, ha⟩ := exists_equatorPoint (x.val (e,false)) (hx false)
      obtain ⟨b, hb⟩ := exists_equatorPoint (x.val (e,true)) (hx true)
      refine ⟨(x.val (e,false),a,b), ?_⟩
      intro k
      cases k <;> simp [stageCoordinate, he, ha, hb]
  choose p hp using hpoint
  refine ⟨p, Subtype.ext ?_⟩
  funext d
  rcases d with ⟨e,b⟩
  exact hp e b

omit [Fintype E] in
theorem stage_pathConnected (s : Finset E) : PathConnectedSpace (edgeStage s) := by
  let : SimplyConnectedSpace UnitSphere :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  exact (stageParam_surjective s).pathConnectedSpace (stageParam s).continuous

omit [Fintype E] in
/-- The actual dart-sphere ambient space has zero first integral homology. -/
theorem ambient_homologyOne_zero :
    IsZero ((TopCat.toSSet.obj (TopCat.of (Ambient E))).homology Zₘ 1) := by
  let : SimplyConnectedSpace UnitSphere :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let x : Ambient E := fun _ ↦ nativePole false
  let : Subsingleton (FundamentalGroup (Ambient E) x) :=
    (FundamentalGroup.piMulEquiv x).injective.subsingleton
  let : Subsingleton (Group.Abelianization (FundamentalGroup (Ambient E) x)) :=
    (Group.Abelianization.surjective_of _).subsingleton
  change IsZero (((singularChains ℤ).obj (TopCat.of (Ambient E))).homology 1)
  have := (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (Ambient E)) x).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

include φ in
theorem vertex_relativeHomologyOne_zero : IsZero ((vertexPair G).singularHomology Zₘ 1) := by
  let : PathConnectedSpace (vertexPair G).snd := vertex_pathConnected G φ
  exact relativeHomologyOne_zero_of_connected (vertexPair G) ambient_homologyOne_zero

omit [Fintype E] in
theorem stage_relativeHomologyOne_zero (s : Finset E) :
    IsZero ((stagePair s).singularHomology Zₘ 1) := by
  let : PathConnectedSpace (stagePair s).snd := stage_pathConnected s
  exact relativeHomologyOne_zero_of_connected (stagePair s) ambient_homologyOne_zero

end JainFirst.Pairwise.GraphCoefficients
