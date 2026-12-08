module

public import JainFirst.Unconditional.NativeStripConvergence.Carriers
public import JainFirst.Unconditional.NativeStripChainConvergence.RelativeClass
public import JainFirst.Unconditional.Extraction.PositiveFaceBuildings
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
import all JainFirst.Unconditional.NativeStripConvergence.Carriers

/-!
# Broken-end acceptance: a strip collar realized in its native class fibre (generic part)

Blueprint action `strip-gluing--broken-end-acceptance`.

Let `D` be a native geometry with explicit unary strip data at the labels `(a, b)` (`hData`), a fixed mark
`d` and closed labels. The published homeomorphism
`ψ = unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb` identifies the native unary
moduli with the original translation quotient `StripModuli input output`. A punctured strip collar is a
curve `w : Ioo 0 ε → {nonstationary strips}` whose quotient curve `t ↦ stripPoint (w t)` is an open
embedding. This file transports it through `ψ` into the class fibre:

* `moduliCurve`: the native moduli points of the strips `w t` filled at the mark `d`
  (`unaryConfigurationOfStrip`); `moduliCurve_eq`: it is `ψ.symm` of the strip curve;
* `polygonCurve`, `isOpenEmbedding_polygonCurve`: when every strip of the curve has strip class `B`, the curve
  lies in the one-dimensional stratum `D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B`
  (the collar itself supplies the interval neighbourhood) and is an open embedding into it;
* `ClassFibreCollar`: the named structure of such a realization (parameter interval, strip curve, open image,
  homeomorphism, native configurations, their read-back strips and moduli points, transport through `ψ`), and
  its construction `ClassFibreCollar.ofStrip`; `ClassFibreCollar.passage`: passage back to `StripModuli` gives
  exactly the strip point of the curve;
* class lemmas: the class of a filled strip is its labelled strip class (`moduliClass_moduliCurve`), labelled
  strip classes add with original polygon classes (`stripClassWithLabels_add`), and the class of the unary
  face `isolatedFace` of a pair of isolated classes is the sum of the labelled classes of any two
  representatives (`positiveBrokenClass_isolatedFace`);
* transport lemmas along equalities of strip data and labels (`stripModuliTransport`, …).

Nothing is assumed about convergence, coverage, Sobolev realization or frames.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.BrokenEndAcceptance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Topology -/

/-- An open embedding whose values satisfy `P` lifts to an open embedding into the subtype `{y // P y}`. -/
theorem isOpenEmbedding_subtypeMk {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    {P : Y → Prop} {f : T → Y} (hf : IsOpenEmbedding f) (hP : ∀ t, P (f t)) :
    IsOpenEmbedding (fun t ↦ (⟨f t, hP t⟩ : {y // P y})) := by
  have hc : Continuous (fun t ↦ (⟨f t, hP t⟩ : {y // P y})) := hf.continuous.subtype_mk hP
  have hrange : range (fun t ↦ (⟨f t, hP t⟩ : {y // P y})) = Subtype.val ⁻¹' range f := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩
  refine ⟨IsEmbedding.of_comp hc continuous_subtype_val hf.isEmbedding, ?_⟩
  rw [hrange]
  exact hf.isOpen_range.preimage continuous_subtype_val

/-! ### The class fibre and its one-dimensional stratum -/

section ClassFibre

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))} {B : NativeInterface.RelativeClass L}

/-- The lift of a curve of native moduli points of class `B` to the class fibre. -/
def fibreCurve {T : Type*} (f : T → D.Moduli X x z) (hB : ∀ t, D.moduliClass X x z (f t) = B) :
    T → {v : D.Moduli X x z // D.moduliClass X x z v = B} :=
  fun t ↦ ⟨f t, hB t⟩

/-- The class-fibre lift of an open embedding is an open embedding. -/
theorem isOpenEmbedding_fibreCurve {T : Type*} [TopologicalSpace T] {f : T → D.Moduli X x z}
    (hf : IsOpenEmbedding f) (hB : ∀ t, D.moduliClass X x z (f t) = B) :
    IsOpenEmbedding (fibreCurve f hB) :=
  isOpenEmbedding_subtypeMk hf hB

/-- Along an open-embedded curve parametrized by an open interval, every point of the class fibre has the
interval neighbourhood of `OneDimensionalPolygons`: the image of the curve, homeomorphic to the interval. -/
theorem oneDimensional_fibreCurve {ε : ℝ} {f : Ioo (0 : ℝ) ε → D.Moduli X x z}
    (hf : IsOpenEmbedding f) (hB : ∀ t, D.moduliClass X x z (f t) = B) (t : Ioo (0 : ℝ) ε) :
    ∃ U : Set {v : D.Moduli X x z // D.moduliClass X x z v = B}, U ∈ 𝓝 (fibreCurve f hB t) ∧
      ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V) :=
  ⟨range (fibreCurve f hB), (isOpenEmbedding_fibreCurve hf hB).isOpen_range.mem_nhds ⟨t, rfl⟩,
    Ioo 0 ε, isOpen_Ioo, ⟨(isOpenEmbedding_fibreCurve hf hB).isEmbedding.toHomeomorph.symm⟩⟩

/-- The curve in the one-dimensional stratum `D.OneDimensionalPolygons X x z B` of the class fibre. -/
def polygonCurve {ε : ℝ} (f : Ioo (0 : ℝ) ε → D.Moduli X x z) (hf : IsOpenEmbedding f)
    (hB : ∀ t, D.moduliClass X x z (f t) = B) : Ioo (0 : ℝ) ε → D.OneDimensionalPolygons X x z B :=
  fun t ↦ ⟨fibreCurve f hB t, oneDimensional_fibreCurve hf hB t⟩

/-- The polygon curve is an open embedding into the one-dimensional stratum. -/
theorem isOpenEmbedding_polygonCurve {ε : ℝ} {f : Ioo (0 : ℝ) ε → D.Moduli X x z}
    (hf : IsOpenEmbedding f) (hB : ∀ t, D.moduliClass X x z (f t) = B) :
    IsOpenEmbedding (polygonCurve f hf hB) :=
  isOpenEmbedding_subtypeMk (isOpenEmbedding_fibreCurve hf hB) (oneDimensional_fibreCurve hf hB)

/-- The moduli point of the polygon curve at `t` is `f t`. -/
theorem polygonCurve_val {ε : ℝ} (f : Ioo (0 : ℝ) ε → D.Moduli X x z) (hf : IsOpenEmbedding f)
    (hB : ∀ t, D.moduliClass X x z (f t) = B) (t : Ioo (0 : ℝ) ε) :
    (polygonCurve f hf hB t).val.val = f t := rfl

/-- The moduli class of the moduli point of a configuration is its configuration class. -/
theorem moduliClass_moduliPoint (u : D.Configurations X x z) :
    D.moduliClass X x z (moduliPoint D X x z u) = D.configurationClass X x z u := by
  unfold moduliPoint
  rfl

/-- A face of a consumer, of class `B`, whose codimension-one face is a positive broken face `pf`, names the
class of `pf`. -/
theorem positiveBrokenClass_eq_of_face {J : O → SmoothAlmostComplexStructure I M}
    {μ : ∀ a, DiscClass (L a) → ℤ} (f : Gluing.FacesOfClass D J μ X x z B)
    (pf : Floer.V2.PositiveBroken D X x z) (hf : f.val = Sum.inl pf) :
    Floer.V2.positiveBrokenClass D X x z pf = B := by
  have h := f.property
  rw [hf] at h
  exact h

end ClassFibre

/-! ### Strips with the same map -/

section Strips

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

/-- Two strips with the same compactified map are equal (all other fields are propositions). -/
theorem strip_eq_of_map_eq {i o : HamiltonianChord A L₀ L₁} {u v : Strip A i o}
    (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

/-- Nonstationary strips with the same map have the same translation class. -/
theorem stripPoint_eq_of_map_eq {i o : HamiltonianChord A L₀ L₁}
    {u v : {w : Strip A i o // w.Nonstationary}} (h : u.val.map = v.val.map) :
    stripPoint A i o u = stripPoint A i o v := by
  rw [Subtype.ext (strip_eq_of_map_eq h)]

end Strips

/-! ### Transport along equalities of strip data and labels -/

section Transport

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A A' : StripData form} {L₀ L₀' L₁ L₁' : Set M}

/-- Transport of the translation quotient along equalities of strip data and branes (a homeomorphism; the
identity after substitution). -/
def stripModuliTransport (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    (i o : HamiltonianChord A L₀ L₁) :
    StripModuli i o ≃ₜ StripModuli (chordTransport hA h₀ h₁ i) (chordTransport hA h₀ h₁ o) := by
  subst hA h₀ h₁
  exact Homeomorph.refl _

/-- The quotient transport sends the class of a strip to the class of its transport. -/
theorem stripModuliTransport_stripPoint (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {i o : HamiltonianChord A L₀ L₁} (u : {w : Strip A i o // w.Nonstationary}) :
    stripModuliTransport hA h₀ h₁ i o (stripPoint A i o u) =
      stripPoint A' _ _ (nonstationaryTransport hA h₀ h₁ u) := by
  subst hA h₀ h₁
  rfl

/-- The transport of a strip has the same compactified map. -/
theorem nonstationaryTransport_map (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {i o : HamiltonianChord A L₀ L₁} (u : {w : Strip A i o // w.Nonstationary}) :
    (nonstationaryTransport hA h₀ h₁ u).val.map = u.val.map := by
  subst hA h₀ h₁
  rfl

/-- The transport of a strip curve whose quotient curve is an open embedding has the same property. -/
theorem isOpenEmbedding_stripPoint_transport {T : Type*} [TopologicalSpace T]
    (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁') {i o : HamiltonianChord A L₀ L₁}
    (g : T → {s : Strip A i o // s.Nonstationary})
    (hg : IsOpenEmbedding (fun t ↦ stripPoint A i o (g t))) :
    IsOpenEmbedding (fun t ↦ stripPoint A' _ _ (nonstationaryTransport hA h₀ h₁ (g t))) := by
  subst hA h₀ h₁
  exact hg

/-- Polygon-class addition is preserved by the transport. -/
theorem polygonClass_transport_add (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {i m o : HamiltonianChord A L₀ L₁} (w : {s : Strip A i o // s.Nonstationary})
    (u : {s : Strip A m o // s.Nonstationary}) (v : {s : Strip A i m // s.Nonstationary})
    (h : w.val.polygonClass = u.val.polygonClass + v.val.polygonClass) :
    (nonstationaryTransport hA h₀ h₁ w).val.polygonClass =
      (nonstationaryTransport hA h₀ h₁ u).val.polygonClass +
        (nonstationaryTransport hA h₀ h₁ v).val.polygonClass := by
  subst hA h₀ h₁
  exact h

end Transport

/-! ### The unary native side -/

section Unary

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {a b : O}

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
  ⟨UnaryStrip.polygonData (D.pairData a b) d,
    explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))

/-- Filling a nonstationary strip at the mark `d` and reading the native strip back gives the same strip. -/
theorem unaryConfigurationStrip_ofStrip {input output : D.Generators a b}
    (v : {w : Strip (D.pairData a b) input output // w.Nonstationary}) :
    unaryConfigurationStrip D a b input output hData
        (unaryConfigurationOfStrip D a b input output hData d hLa hLb v) = v :=
  Subtype.ext (strip_eq_of_map_eq
    (unaryConfigurationStrip_ofStrip_map D a b input output hData d hLa hLb v))

/-- The published homeomorphism sends the moduli point of a filled strip to the class of the strip. -/
theorem homeomorph_moduliPoint_ofStrip {input output : D.Generators a b}
    (v : {w : Strip (D.pairData a b) input output // w.Nonstationary}) :
    unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb
        (moduliPoint D ![a, b] (unaryInputs D a b input) output
          (unaryConfigurationOfStrip D a b input output hData d hLa hLb v)) =
      stripPoint (D.pairData a b) input output v := by
  rw [← stripPoint_unaryConfigurationStrip hData input output d hLa hLb,
    unaryConfigurationStrip_ofStrip hData d hLa hLb v]

/-- The inverse of the published homeomorphism sends the class of a strip to the moduli point of the strip
filled at the mark `d`. -/
theorem symm_stripPoint {input output : D.Generators a b}
    (v : {w : Strip (D.pairData a b) input output // w.Nonstationary}) :
    (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).symm
        (stripPoint (D.pairData a b) input output v) =
      moduliPoint D ![a, b] (unaryInputs D a b input) output
        (unaryConfigurationOfStrip D a b input output hData d hLa hLb v) := by
  rw [← homeomorph_moduliPoint_ofStrip hData d hLa hLb v, Homeomorph.symm_apply_apply]

/-- The forward map of the published homeomorphism does not depend on the mark. -/
theorem homeomorph_apply_mark {input output : D.Generators a b} (d' : PolygonDomain 1)
    (hLa' : IsClosed (L a)) (hLb' : IsClosed (L b))
    (q : D.Moduli ![a, b] (unaryInputs D a b input) output) :
    unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb q =
      unaryConfigurationModuliHomeomorph D a b input output hData d' hLa' hLb' q := by
  unfold unaryConfigurationModuliHomeomorph
  rfl

/-- The integral class of the moduli point of a filled strip is the labelled class of the strip. -/
theorem moduliClass_ofStrip {input output : D.Generators a b}
    (v : {w : Strip (D.pairData a b) input output // w.Nonstationary}) :
    D.moduliClass ![a, b] (unaryInputs D a b input) output
        (moduliPoint D ![a, b] (unaryInputs D a b input) output
          (unaryConfigurationOfStrip D a b input output hData d hLa hLb v)) =
      stripClassWithLabels D a b v.val := by
  rw [moduliClass_moduliPoint,
    (unaryConfigurationStrip_readback D a b input output hData
      (unaryConfigurationOfStrip D a b input output hData d hLa hLb v)).2.2.1,
    unaryConfigurationStrip_ofStrip hData d hLa hLb v]

/-- Labelled strip classes add whenever the original polygon classes add. -/
theorem stripClassWithLabels_add {i m o : D.Generators a b} (w : Strip (D.pairData a b) i o)
    (u : Strip (D.pairData a b) m o) (v : Strip (D.pairData a b) i m)
    (h : w.polygonClass = u.polygonClass + v.polygonClass) :
    stripClassWithLabels D a b w = stripClassWithLabels D a b u + stripClassWithLabels D a b v := by
  rw [← NativeStripChainConvergence.stripClassIntoLabels_eq L a b D w,
    ← NativeStripChainConvergence.stripClassIntoLabels_eq L a b D u,
    ← NativeStripChainConvergence.stripClassIntoLabels_eq L a b D v, h, map_add]

/-- The integral class of the rigid native point of an isolated strip class is the labelled class of any
nonstationary representative of that class. -/
theorem moduliClass_rigidOfIsolated {m o : D.Generators a b} (q : IsolatedStrip m o)
    (u : {w : Strip (D.pairData a b) m o // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) m o u = q.val) :
    D.moduliClass ![a, b] (unaryInputs D a b m) o
        (rigidPoint D ![a, b] (unaryInputs D a b m) o (rigidOfIsolated hData d hLa hLb q)) =
      stripClassWithLabels D a b u.val := by
  have h : rigidPoint D ![a, b] (unaryInputs D a b m) o (rigidOfIsolated hData d hLa hLb q) =
      (unaryConfigurationModuliHomeomorph D a b m o hData d hLa hLb).symm q.val := by
    unfold rigidPoint rigidOfIsolated
    rfl
  rw [h, ← hu, symm_stripPoint hData d hLa hLb u, moduliClass_ofStrip hData d hLa hLb u]

/-- The transport of a unary rigid point does not change its integral class. -/
theorem moduliClass_rigidTransport {X X' : Fin 2 → O} (hX : X = X')
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ)} (hx : HEq x x')
    {z : D.Generators (X 0) (X (Fin.last 1))} {z' : D.Generators (X' 0) (X' (Fin.last 1))}
    (hz : HEq z z') (p : D.Rigid X x z) :
    D.moduliClass X' x' z' (rigidPoint D X' x' z' (rigidTransport hX hx hz p)) =
      D.moduliClass X x z (rigidPoint D X x z p) := by
  subst hX
  cases hx
  cases hz
  rfl

/-- **The class of the designated unary broken face.** The class `positiveBrokenClass` of the face
`isolatedFace mid q₀ q₁` (`q₀ : mid → output`, `q₁ : input → mid`) is the sum of the labelled classes of any
two nonstationary representatives `v ∈ q₁` (input side) and `u ∈ q₀` (output side). -/
theorem positiveBrokenClass_isolatedFace {i m o : D.Generators a b} (q₀ : IsolatedStrip m o)
    (q₁ : IsolatedStrip i m) (u : {w : Strip (D.pairData a b) m o // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) i m // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) m o u = q₀.val) (hv : stripPoint (D.pairData a b) i m v = q₁.val) :
    Floer.V2.positiveBrokenClass D ![a, b] (unaryInputs D a b i) o
        (isolatedFace hData d hLa hLb m q₀ q₁) =
      stripClassWithLabels D a b v.val + stripClassWithLabels D a b u.val := by
  have h₁ := moduliClass_rigidTransport (unaryBlock_innerPath a b).symm
    (unaryBlock_innerTuple_heq i).symm HEq.rfl (rigidOfIsolated hData d hLa hLb q₁)
  have h₀ := moduliClass_rigidTransport (unaryBlock_outerPath a b).symm
    (unaryBlock_replaceTuple_heq i m).symm (unaryBlock_outerOutput_heq o).symm
    (rigidOfIsolated hData d hLa hLb q₀)
  have c₁ := moduliClass_rigidOfIsolated hData d hLa hLb q₁ v hv
  have c₀ := moduliClass_rigidOfIsolated hData d hLa hLb q₀ u hu
  unfold rigidPoint at h₁ h₀ c₁ c₀
  unfold Floer.V2.positiveBrokenClass isolatedFace unaryFace
  dsimp only
  rw [h₁, h₀, c₁, c₀]

/-! ### The moduli curve of a strip curve -/

variable {input output : D.Generators a b}

/-- **The native moduli curve of a strip curve:** the moduli points of the strips `w t` filled at the mark
`d`. -/
def moduliCurve {T : Type*} (w : T → {v : Strip (D.pairData a b) input output // v.Nonstationary}) :
    T → D.Moduli ![a, b] (unaryInputs D a b input) output :=
  fun t ↦ moduliPoint D ![a, b] (unaryInputs D a b input) output
    (unaryConfigurationOfStrip D a b input output hData d hLa hLb (w t))

/-- The moduli curve is the transport of the strip curve through the inverse of the published
homeomorphism. -/
theorem moduliCurve_eq {T : Type*}
    (w : T → {v : Strip (D.pairData a b) input output // v.Nonstationary}) :
    moduliCurve hData d hLa hLb w = fun t ↦
      (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).symm
        (stripPoint (D.pairData a b) input output (w t)) :=
  funext fun t ↦ (symm_stripPoint hData d hLa hLb (w t)).symm

/-- The moduli curve of a strip curve whose quotient curve is an open embedding is an open embedding. -/
theorem isOpenEmbedding_moduliCurve {T : Type*} [TopologicalSpace T]
    (w : T → {v : Strip (D.pairData a b) input output // v.Nonstationary})
    (hw : IsOpenEmbedding (fun t ↦ stripPoint (D.pairData a b) input output (w t))) :
    IsOpenEmbedding (moduliCurve hData d hLa hLb w) := by
  rw [moduliCurve_eq hData d hLa hLb w]
  exact (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).symm.isOpenEmbedding.comp
    hw

/-- The integral class of the moduli curve at `t` is the labelled class of the strip `w t`. -/
theorem moduliClass_moduliCurve {T : Type*}
    (w : T → {v : Strip (D.pairData a b) input output // v.Nonstationary}) (t : T) :
    D.moduliClass ![a, b] (unaryInputs D a b input) output (moduliCurve hData d hLa hLb w t) =
      stripClassWithLabels D a b (w t).val :=
  moduliClass_ofStrip hData d hLa hLb (w t)

end Unary

end JainFirst.Unconditional.BrokenEndAcceptance
