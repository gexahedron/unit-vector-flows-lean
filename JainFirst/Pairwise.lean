module

public import JainFirst.GraphRelabel
public import JainFirst.CubicReduction
public import JainFirst.GraphPolynomialFlow
public import JainFirst.Pairwise.VertexCounts
public import JainFirst.Pairwise.EdgeReplacement
public import JainFirst.Pairwise.EdgeShear
public import JainFirst.Pairwise.ExplicitTrineChart
public import JainFirst.Pairwise.ScalarBarrierApplication
public import JainFirst.Pairwise.CappedWeightCancellation
public import JainFirst.Pairwise.TorusInvolutionCancellation
public import JainFirst.Pairwise.Revision16
public import JainFirst.Pairwise.BalancedArcRegularity
public import JainFirst.Pairwise.NativeTrinePeriods
public import JainFirst.Pairwise.StripProjection
public import JainFirst.Unconditional.PSS.NarySplitVertex
public import JainFirst.Unconditional.PSS.NarySplitCount
public import JainFirst.Floer.CliffordTorus
public import JainFirst.Floer.UnperturbedChords

/-! # The pairwise route to Jain's first conjecture (§§5–6)

At every stage the complex counts isolated strips between actual Hamiltonian chords on
the vertex brane and a product of equators and antidiagonals. Its coefficients evaluate
at the same polynomial circulation as the vertex counts. The geometric construction in
`WitnessConstruction` is open.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise

open Floer Floer.SplitProduct Unconditional
open TwoBlockAcyclicity

abbrev K := RatFunc (ZMod 2)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Replace precisely the edges of `s` by antidiagonal spheres. -/
def edgeStage (s : Finset E) : Set (Dart E → UnitSphere) :=
  {u | ∀ e, if e ∈ s then (u (e, true) : Vec3) = -(u (e, false) : Vec3)
    else ∀ b : Bool, (u (e, b) : Vec3) 2 = 0}

theorem edgeStage_univ : edgeStage (Finset.univ : Finset E) = Graph.edgeConstraint E := by
  ext u
  simp [edgeStage, Graph.edgeConstraint]

omit [Fintype E] in
theorem edgeStage_empty : edgeStage (∅ : Finset E) = cliffordTorus (Dart E) := by
  ext u
  simp [edgeStage, cliffordTorus, Dart, Prod.forall]

/-- At each stage the cochain module is the function space on the actual chord set.
The exponent vector records the capped weight as a monomial in the edge circulation. -/
structure StageCounts (s : Finset E) where
  datum : StripData (sphereProductForm (Dart E))
  chords : Fintype (HamiltonianChord datum G.vertexConstraint (edgeStage s))
  rigid : ∀ x y : HamiltonianChord datum G.vertexConstraint (edgeStage s), Fintype (IsolatedStrip x y)
  exponent : ∀ {x y : HamiltonianChord datum G.vertexConstraint (edgeStage s)},
    IsolatedStrip x y → E → ℤ

namespace StageCounts

variable {G} {s : Finset E} (C : StageCounts G s)
abbrev Gen := HamiltonianChord C.datum G.vertexConstraint (edgeStage s)

attribute [instance] StageCounts.chords StageCounts.rigid

def matrix (f : E → Kˣ) : Matrix C.Gen C.Gen K := fun y x ↦
  ∑ u : IsolatedStrip x y, (stripWeight f (C.exponent u) : K)

def differential (f : E → Kˣ) : (C.Gen → K) →ₗ[K] (C.Gen → K) :=
  (C.matrix f).mulVecLin

end StageCounts

omit [Fintype V] [Fintype E] in
/-- The two supports at the all-torus stage split by vertex. -/
theorem mem_base_torus (φ : ∀ v, Fin 3 ≃ G.Incident v) (u : Dart E → UnitSphere) :
    u ∈ edgeStage (∅ : Finset E) ↔
      ∀ v, PSS.blockRestrict (PSS.vertexDartEquiv G φ) v u ∈ cliffordTorus (Fin 3) := by
  rw [edgeStage_empty]
  constructor
  · exact fun h v i ↦ h _
  · intro h d
    obtain ⟨⟨v, i⟩, rfl⟩ := (PSS.vertexDartEquiv G φ).surjective d
    exact h v i

open PSS in
/-- Geometric inputs for the split mixed pair. Each factor uses the actual trine
and equator torus. The cap-weight comparison is needed only for a strip inserted
in one block. The product count and the tuple of generators are then determined. -/
structure VertexProduct (φ : ∀ v, Fin 3 ≃ G.Incident v) (f : E → Kˣ) (C : StageCounts G ∅) where
  factor : V → StripData (sphereProductForm (Fin 3))
  constant : ℝ
  splitH : ∀ t x, C.datum.hamiltonian (t, x) =
    constant + ∑ v, (factor v).hamiltonian (t, blockRestrict (vertexDartEquiv G φ) v x)
  splitJ : ∀ t (x : Dart E → UnitSphere) (w : TangentSpace (sphereProductModel (Dart E)) x) v i,
    C.datum.complexStructure.tangentEndomorphism (t, x) w (vertexDartEquiv G φ ⟨v, i⟩) =
      (factor v).complexStructure.tangentEndomorphism (t, blockRestrict (vertexDartEquiv G φ) v x)
        (fun j ↦ w (vertexDartEquiv G φ ⟨v, j⟩)) i
  stationary : ∀ v (x : HamiltonianChord (factor v) trine (cliffordTorus (Fin 3))),
    IsOpen ({chordStationaryStrip (factor v) x} : Set (Strip (factor v) x x))
  coords : ∀ v, HamiltonianChord (factor v) trine (cliffordTorus (Fin 3)) ≃ Fin 4
  finite : ∀ v (x y : HamiltonianChord (factor v) trine (cliffordTorus (Fin 3))),
    Fintype (IsolatedStrip x y)
  exponent : ∀ v {x y : HamiltonianChord (factor v) trine (cliffordTorus (Fin 3))},
    IsolatedStrip x y → Fin 3 → ℤ
  mark : ∀ v {x y : HamiltonianChord (factor v) trine (cliffordTorus (Fin 3))},
    IsolatedStrip x y → Bool
  insertedWeight : let ι := vertexDartEquiv G φ
    let L := mem_vertexConstraint_iff G φ
    let T := mem_base_torus G φ
    let cr := chordRestrict ι factor C.datum splitH L T
    ∀ (x y : C.Gen) v (h : ∀ w, w ≠ v → cr w x = cr w y) (q : IsolatedStrip (cr v x) (cr v y)),
      stripWeight f (C.exponent ((narySplitRigidEquiv ι factor C.datum splitH splitJ L T stationary
        (x := x) (y := y)).symm ⟨v, ⟨h⟩, q⟩)) =
      stripWeight (fun i ↦ f (φ v i).val.1) (exponent v q)

namespace VertexProduct

open PSS

variable {G} {φ : ∀ v, Fin 3 ≃ G.Incident v} {f : E → Kˣ} {C : StageCounts G ∅}
    (B : VertexProduct G φ f C)

def vertex (v : V) : VertexStrips (fun i ↦ f (φ v i).val.1) where
  Strip x y := IsolatedStrip ((B.coords v).symm x) ((B.coords v).symm y)
  finite _ _ := B.finite v _ _
  exponent := B.exponent v
  mark := B.mark v

def tuples : C.Gen ≃ (V → Fin 4) :=
  (blockChordEquiv (vertexDartEquiv G φ) B.factor C.datum B.splitH
    (mem_vertexConstraint_iff G φ) (mem_base_torus G φ)).trans (Equiv.piCongrRight B.coords)

theorem matrix_zero_in_order (o : VertexEndOrder)
    (h : ∀ v, (o.strips (B.vertex v)).Identities) : C.matrix f = 0 := by
  classical
  let := B.finite
  let coeff := fun v (x y : HamiltonianChord (B.factor v) trine (cliffordTorus (Fin 3))) ↦
    ∑ q : IsolatedStrip x y, (stripWeight (fun i ↦ f (φ v i).val.1) (B.exponent v q) : K)
  have hz v x y : coeff v x y = 0 := by
    obtain ⟨i, rfl⟩ := (B.coords v).symm.surjective x
    obtain ⟨j, rfl⟩ := (B.coords v).symm.surjective y
    exact congrFun (congrFun (o.count_zero (B.vertex v) (h v)) j) i
  ext y x
  change (∑ q : IsolatedStrip x y, (stripWeight f (C.exponent q) : K)) = 0
  rw [sum_isolatedStrip_eq_splitCoeff (vertexDartEquiv G φ) B.factor C.datum B.splitH B.splitJ
    (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) B.stationary _
    (fun v _ _ q ↦ (stripWeight (fun i ↦ f (φ v i).val.1) (B.exponent v q) : K))
    (fun v hv q ↦ congrArg Units.val (B.insertedWeight x y v hv q))]
  change splitCoeff coeff _ _ = 0
  simp [splitCoeff, hz]

theorem matrix_zero (h : ∀ v, (B.vertex v).Identities) : C.matrix f = 0 :=
  B.matrix_zero_in_order .native h

end VertexProduct

/-- Each replacement supplies its off-diagonal identity and the two continuation
maps and homotopy in `EdgeComparison`. The terminal Hamiltonian convention is supplied on the selected graph data by
`Polygon.selectedGeometry_disjointZero`. -/
structure GraphStripWitness (φ : ∀ v, Fin 3 ≃ G.Incident v) (f : E → Kˣ)
    (o : VertexEndOrder := .native) where
  stage : ∀ s : Finset E, StageCounts G s
  square : ∀ s, ((stage s).differential f).comp ((stage s).differential f) = 0
  base : VertexProduct G φ f (stage ∅)
  identities : ∀ v, (o.strips (base.vertex v)).Identities
  replaceEdge : ∀ s (e : E), e ∉ s →
    EdgeComparison ((stage (insert e s)).differential f) ((stage s).differential f)
  finalHamiltonian : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∀ t x, (stage Finset.univ).datum.hamiltonian (t, x) = 0

namespace GraphStripWitness

variable {G} {φ : ∀ v, Fin 3 ≃ G.Incident v} {f : E → Kˣ} {o : VertexEndOrder}
    (W : GraphStripWitness G φ f o)

theorem base_nonacyclic : ¬ Acyclic ((W.stage ∅).differential f) := by
  have hm := W.base.matrix_zero_in_order o W.identities
  have hd : (W.stage ∅).differential f = 0 := by simp [StageCounts.differential, hm]
  intro h
  obtain ⟨z, hz⟩ := h (fun _ ↦ 1) (by simp [hd])
  have := congrFun hz (W.base.tuples.symm (fun _ ↦ 0))
  simp [hd] at this

theorem stage_nonacyclic (s : Finset E) : ¬ Acyclic ((W.stage s).differential f) := by
  induction s using Finset.induction_on with
  | empty => exact W.base_nonacyclic
  | insert e s he ih =>
    exact fun h ↦ ih ((W.replaceEdge s e he).torus_acyclic (W.square _) (W.square _) h)

include W in
theorem intersection : (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  by_contra hn
  have empty : IsEmpty (W.stage Finset.univ).Gen := ⟨fun x ↦ hn (by
    rw [← edgeStage_univ]
    exact (nonempty_chord_iff_of_zero_hamiltonian (W.finalHamiltonian hn)).mp ⟨x⟩)⟩
  let := empty
  exact W.stage_nonacyclic Finset.univ (fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)

end GraphStripWitness

/-- Fix one circulation before asking for any analytic input. -/
def graphCirculation (hb : G.Bridgeless) : E → Kˣ :=
  Classical.choose (G.exists_rational_weightFlow hb)

omit [Fintype V] in
theorem graphCirculation_conserved (hb : G.Bridgeless) (v : V) :
    G.divergence (fun e ↦ (graphCirculation G hb e : K)) v = 0 :=
  (Classical.choose_spec (G.exists_rational_weightFlow hb)) v

omit [Fintype V] in
theorem graphCirculation_vertex (hb : G.Bridgeless) (v : V) (φ : Fin 3 ≃ G.Incident v) :
    ∑ i, (graphCirculation G hb (φ i).val.1 : K) = 0 := by
  let := Fintype.ofFinite (G.Incident v)
  rw [φ.sum_comp (fun d ↦ (graphCirculation G hb d.val.1 : K))]
  simpa only [Graph.divergence_eq_sum_incident, CharTwo.neg_eq, ite_self] using
    graphCirculation_conserved G hb v

/-- The native trine disc character is the same monomial used by the graph
count. Its exponents have a minus sign because λᵢ is the inverse circulation. -/
theorem trineCharacter_eq_stripWeight (f : Fin 3 → Kˣ) (b : IntegralTrineRelativeSecondHomology) :
    (NativeTrineWeights.nativeTrineCharacter (fun i ↦ (f i)⁻¹) b).toMul =
      stripWeight f (-NativeTrineWeights.nativeTrineDoubleDegrees b) := by
  rw [NativeTrineWeights.nativeTrineCharacter_apply]
  simp [stripWeight, zpow_neg]

/-- The oriented cap on either clean circle has the product of the three inverse
circulation weights used by the graph strip count. -/
theorem commonCircleCap_stripWeight (f : Fin 3 → Kˣ) (reverse : Bool) :
    stripWeight f (-NativeTrineWeights.nativeTrineDoubleDegrees
      (NativeTrineWeights.commonCircleCapClass reverse)) = ∏ i, (f i)⁻¹ := by
  rw [← trineCharacter_eq_stripWeight]
  exact NativeTrineWeights.nativeTrineCharacter_commonCircleCap (fun i ↦ (f i)⁻¹) reverse

/-- The outstanding construction is restricted to the conserved rational-function
weights and nonempty loopless cubic graphs. -/
def WitnessConstruction (o : VertexEndOrder := .native) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ hb : G.Bridgeless,
    ∃ φ : ∀ v, Fin 3 ≃ G.Incident v, Nonempty (GraphStripWitness G φ (graphCirculation G hb) o)

theorem jainFirstConjecture_of_witnesses {o : VertexEndOrder} (h : WitnessConstruction o) :
    JainFirstConjecture := by
  apply jainFirst_of_small
  intro V E _ _ G hb
  apply G.exists_unitFlow_of_cubic hb
  intro V E _ _ G hl hc hb
  cases isEmpty_or_nonempty E with
  | inl he =>
    let := he
    exact ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun _ ↦ by simp [Graph.divergence]⟩
  | inr he =>
    let := he
    obtain ⟨φ, ⟨W⟩⟩ := h G hl hc hb
    exact G.sphereIntersection_iff.mp W.intersection

end JainFirst.Pairwise
