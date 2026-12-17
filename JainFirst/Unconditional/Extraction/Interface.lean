module

public import JainFirst.Unconditional.Extraction.BuildingAccounting
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.GeometricCounts
import all JainFirst.PaperFaithful.RootNative

/-!
# Gate 3 / Gate 4 interface for the native compactifications

`PaperFaithful.NativeCompactificationAcceptance D J μ` is split here into three exact
propositions about the same geometry, structure and Maslov function:

* `PolygonExtraction D J` (Gate 3): unrestricted bounded-energy extraction and cross-class
  finiteness of rigid polygons, for every positive arity;
* `FaceBuildings.Gate3Accepted` (Gate 3): the full buildings assigned to interior points and
  to the retained faces, their realization, injectivity, classes and boundary exhaustion;
* `FaceBuildings.Gate4Accepted` (Gate 4, with a topological assembly): every face is a limit
  of the one-dimensional stratum, and the per-class compact one-manifold whose sequential
  convergence is exactly `FullConverges` to the assigned buildings.

`nativeCompactificationAcceptance_of_gates` proves that the three together give the consumed
acceptance, and `graphNativeCompactifications_of_gates` does so for the three literal
geometries of `PaperFaithful.GraphNativeCompactifications`. These are **conditional
adapters**: every hypothesis is open, except `FullBuildingRealization`, which is proved in
`BuildingAccounting`. Two clauses of the original acceptance are derived here rather than
assumed: positivity of the number of edges of each face building (from `FaceRealization`)
and the class of every limit of an admissible sequence.
-/

public noncomputable section

open CategoryTheory Filter Function Set TauCeti Topology JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

section General

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (μ : ∀ a, DiscClass (L a) → ℤ)

/-- The admissible configurations of the one-dimensional class-`B` stratum, exactly as in
`CompactificationAcceptance`. -/
def admissible {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) :
    Set (D.Configurations X x z) :=
  {u | ∃ v : D.OneDimensionalPolygons X x z B, moduliPoint D X x z u = v.val.val}

/-- Gate 3, package G3-E/G3-K: unrestricted bounded-energy extraction and cross-class
finiteness, in every positive arity. This is the first conjunct of
`NativeCompactificationAcceptance`, verbatim. -/
def PolygonExtraction : Prop :=
  ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    StableExtractionAcceptance D J X x z ∧ FiniteRealizedClassesAcceptance D X x z

/-- The full buildings that Gate 3 assigns to the interior points (first component) and
to the retained codimension-one faces (second component). -/
abbrev FaceBuildings : Type :=
  (∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
    D.OneDimensionalPolygons X x z B → FullBuilding D J) ×
  (∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    NativeInterface.CodimensionOneFaces D J μ X x z → FullBuilding D J)

variable {D J μ} in
/-- The building of an unbroken one-dimensional point. -/
abbrev FaceBuildings.interior (F : FaceBuildings D J μ) := F.1

variable {D J μ} in
/-- The building of a retained codimension-one face. -/
abbrev FaceBuildings.face (F : FaceBuildings D J μ) := F.2

variable {D J μ}

/-- The full-building map on the stable compactification set. -/
def FaceBuildings.toFull (F : FaceBuildings D J μ) (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) :
    Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J :=
  Sum.elim (F.interior n X x z B) (fun f ↦ F.face n X x z f.val)

/-- Gate 3, packages G3-F, G3-I and G3-X on fixed face buildings: injectivity, face and
interior realization, face classes, interior classes, and exhaustion of all limits with at
least one edge of admissible sequences by retained faces. -/
def FaceBuildings.Gate3Accepted (F : FaceBuildings D J μ) : Prop :=
  ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
    Injective (F.toFull n X x z B) ∧
    (∀ f, FaceRealization D J μ X x z f (F.face n X x z f)) ∧
    (∀ f, (F.face n X x z f).class D J = Floer.V2.stableEndClass D J μ X x z f) ∧
    InteriorRealization D J μ X x z B (F.toFull n X x z B) ∧
    (∀ v, (F.interior n X x z B v).class D J = B) ∧
    ∀ u b, (∀ m, u m ∈ admissible D X x z B) → FullConverges D J X x z u b →
      0 < b.out.val.edges → ∃ f, F.face n X x z f = b

/-- Gate 4 with the topological assembly: every face is a limit of the one-dimensional
stratum, and the per-class compact one-manifold with boundary exactly the faces, whose
sequential convergence is `FullConverges` to the assigned buildings. -/
def FaceBuildings.Gate4Accepted (F : FaceBuildings D J μ) : Prop :=
  ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
    let C := Floer.V2.StableCompactification D J μ X x z B
    (∀ f : {e : NativeInterface.CodimensionOneFaces D J μ X x z //
        Floer.V2.stableEndClass D J μ X x z e = B},
      ∃ u, (∀ m, u m ∈ admissible D X x z B) ∧ FullConverges D J X x z u (F.face n X x z f.val)) ∧
    ∃ top : TopologicalSpace C, letI := top
      ∃ charts : ChartedSpace (EuclideanHalfSpace 1) C, letI := charts
        CompactSpace C ∧ T2Space C ∧ FirstCountableTopology C ∧
        IsOpenEmbedding (Sum.inl : D.OneDimensionalPolygons X x z B → C) ∧
        DenseRange (Sum.inl : D.OneDimensionalPolygons X x z B → C) ∧
        (𝓡∂ 1).boundary C = range (Sum.inr :
          {e : NativeInterface.CodimensionOneFaces D J μ X x z //
            Floer.V2.stableEndClass D J μ X x z e = B} → C) ∧
        ∀ (seq : ℕ → D.OneDimensionalPolygons X x z B) (c : C),
          Tendsto (Sum.inl ∘ seq) atTop (𝓝 c) ↔
            ∃ u : ℕ → D.Configurations X x z,
              (∀ m, moduliPoint D X x z (u m) = (seq m).val.val) ∧
              FullConverges D J X x z u (F.toFull n X x z B c)

variable (D J)

/-- A face realization has a representative with exactly one edge, hence every
representative of the face building has one edge. -/
theorem out_edges_pos_of_faceRealization {n : ℕ} {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {f : NativeInterface.CodimensionOneFaces D J μ X x z}
    {b : FullBuilding D J} (h : FaceRealization D J μ X x z f b) : 0 < b.out.val.edges := by
  obtain ⟨c, rfl, hc, -⟩ := h
  rw [fullBuilding_out_edges_mk D J c, hc]
  exact Nat.one_pos

/-- The class of the native quotient point of a configuration is its configuration class. -/
theorem moduliClass_moduliPoint {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : D.Configurations X x z) :
    D.moduliClass X x z (moduliPoint D X x z u) = D.configurationClass X x z u := by
  unfold moduliPoint
  rfl

/-- Every full-building limit of an admissible class-`B` sequence has class `B`, by the
eventual class clause of the native convergence. -/
theorem class_eq_of_admissible_fullConverges {n : ℕ} {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {B : NativeInterface.RelativeClass L}
    {u : ℕ → D.Configurations X x z} {b : FullBuilding D J}
    (hu : ∀ m, u m ∈ admissible D X x z B) (h : FullConverges D J X x z u b) :
    b.class D J = B := by
  obtain ⟨c, rfl, r, -, -, -, -, -, -, -, -, -, -, hclass⟩ := h
  obtain ⟨m, hm⟩ := hclass.exists
  obtain ⟨v, hv⟩ := hu m
  rw [fullBuilding_class_mk D J c, ← hm, ← moduliClass_moduliPoint D X x z (u m), hv]
  exact v.val.property

variable {D J}

/-- The three gate propositions give the consumed native compactification acceptance.
Conditional adapter: the three hypotheses are the open work of Gates 3 and 4. -/
theorem nativeCompactificationAcceptance_of_gates (hE : PolygonExtraction D J)
    (F : FaceBuildings D J μ) (h3 : F.Gate3Accepted) (h4 : F.Gate4Accepted) :
    PaperFaithful.NativeCompactificationAcceptance D J μ := by
  unfold PaperFaithful.NativeCompactificationAcceptance
  refine ⟨hE, F.toFull, fullBuildingRealization D J, ?_⟩
  intro n hn X x z B
  obtain ⟨hinj, hface, hfaceClass, hint, hintClass, hexh⟩ := h3 n hn X x z B
  obtain ⟨hlimit, top, charts, hc, ht, hf, ho, hd, hb, hseq⟩ := h4 n hn X x z B
  refine ⟨hinj, ⟨hinj.comp Sum.inr_injective, fun f ↦ ⟨?_, ?_⟩, ?_⟩, ?_, fun f ↦ hface f.val,
    hint, top, charts, hc, ht, hf, ho, hd, hb, hseq⟩
  · exact out_edges_pos_of_faceRealization D J (hface f.val)
  · exact hlimit f
  · intro u b hu hb' hedges
    obtain ⟨f, hfb⟩ := hexh u b hu hb' hedges
    have hcl : Floer.V2.stableEndClass D J μ X x z f = B := by
      rw [← hfaceClass f, hfb]
      exact class_eq_of_admissible_fullConverges D J hu hb'
    exact ⟨⟨f, hcl⟩, hfb⟩
  · rintro (v | f)
    · exact hintClass v
    · exact hfaceClass f.val ▸ f.property

end General

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))

/-- The three literal geometries: the gate propositions on `D`, its source pullback and its
universal pullback give exactly `PaperFaithful.GraphNativeCompactifications`. Conditional
adapter; all six families of hypotheses are open. -/
theorem graphNativeCompactifications_of_gates
    (hD : PolygonExtraction D (fun _ ↦ V4.potentialProductStructure (Dart E)))
    (FD : FaceBuildings D (fun _ ↦ V4.potentialProductStructure (Dart E))
      (PaperFaithful.decoratedMaslov G hc))
    (h3D : FD.Gate3Accepted) (h4D : FD.Gate4Accepted)
    (hS : PolygonExtraction (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart E)))
    (FS : FaceBuildings (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (PaperFaithful.pullbackSourceMaslov G hc))
    (h3S : FS.Gate3Accepted) (h4S : FS.Gate4Accepted)
    (hT : PolygonExtraction (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label)))
      (fun _ ↦ V4.potentialProductStructure (Dart E)))
    (FT : FaceBuildings (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label)))
      (fun _ ↦ V4.potentialProductStructure (Dart E))
      (fun _ ↦ PaperFaithful.decoratedMaslov G hc none))
    (h3T : FT.Gate3Accepted) (h4T : FT.Gate4Accepted) :
    PaperFaithful.GraphNativeCompactifications G hc D :=
  ⟨nativeCompactificationAcceptance_of_gates hD FD h3D h4D,
    nativeCompactificationAcceptance_of_gates hS FS h3S h4S,
    nativeCompactificationAcceptance_of_gates hT FT h3T h4T⟩

end Graph

end JainFirst.Unconditional.Extraction
