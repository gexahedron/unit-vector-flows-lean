module

public import JainFirst.Unconditional.NativeStripConvergence.FaceReading
public import JainFirst.Unconditional.NativeStripConvergence.Applications
public import JainFirst.Unconditional.Extraction.FaceAssembly
public import JainFirst.Unconditional.Gluing.CollarAcceptance
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Extraction.FaceAssembly

/-!
# Native strip convergence, F4: the hypothesis `hdictRead` of the M1 consumer

Blueprint action `collar-coverage--native-strip-convergence` (target F4 of Agent F).

The consumer `Gluing.gluingAtFace_of_stripGluing` (`Gluing/M1Reduction.lean:112`) takes, for face
buildings `F`, a face `f` of class `B`, a transport `π` of the class fibre into the strip quotient
and a broken pair `(u, v)`, the hypothesis

    hdictRead : ∀ seq, nativeConv F X x z B seq (Sum.inr f) →
      ModuliBrokenConverges A (fun m ↦ π (seq m)) u v.

For the unary problem `X = ![a, b]`, `x = unaryInputs D a b input`, `z = output`, the transport is
`π = unaryConfigurationModuliHomeomorph ∘ val ∘ val` (`unaryPolygonStripPoint`, injective:
`unaryPolygonStripPoint_injective`). This file proves `hdictRead` verbatim:

* `hdictRead_of_face_eq`: for every `F` whose value at the face is the published face building
  `positiveFaceBuilding … (unaryFace mid p q)` (explicit hypothesis `hF`);
* `hdictRead_assembled`: for the published assembly `assembledFaceBuildings D J μ hU stat`
  (`Extraction/FaceAssembly.lean`, any stationary assignment `stat`), at a face `f` with
  `f.val = Sum.inl (unaryFace mid p q)`; no hypothesis on the building;
* `exists_hdictRead_assembled`: the same at every positive face `f.val = Sum.inl pf` (its chord and
  components are those of `exists_unaryFace`);
* the trine product and sphere product versions, with only `L a ≠ L b`.

In every case `u`, `v` are ANY nonstationary strips whose classes in the native translation
quotient are the images of the outer component `q` (`u : mid → output`) and of the inner component
`p` (`v : input → mid`) under the published homeomorphism (F3: the chosen representatives do not
matter).
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O}

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
  ⟨UnaryStrip.polygonData (D.pairData a b) d,
    explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)

/-- The transport of the unary class fibre into the native strip quotient used by the M1
consumer: `π = unaryConfigurationModuliHomeomorph ∘ val ∘ val`. -/
def unaryPolygonStripPoint (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (input output : D.Generators a b) (B : NativeInterface.RelativeClass L) :
    D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B →
      StripModuli input output :=
  fun s ↦ unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb s.val.val

/-- The consumer's transport is injective (its hypothesis `hπ`). -/
theorem unaryPolygonStripPoint_injective (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) (input output : D.Generators a b) (B : NativeInterface.RelativeClass L) :
    Injective (unaryPolygonStripPoint hData d hLa hLb input output B) :=
  (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).injective.comp
    (Subtype.val_injective.comp Subtype.val_injective)

/-- **(F4) `hdictRead` for face buildings whose value at the face is the published face
building.** For face buildings `F` with `F.face … f.val = positiveFaceBuilding … (unaryFace mid
p q)` (hypothesis `hF`), the hypothesis `hdictRead` of `Gluing.gluingAtFace_of_stripGluing` holds
for the transport `unaryPolygonStripPoint` and every pair of nonstationary strips `(u, v)` whose
classes are the images of the outer component `q` and the inner component `p`. -/
theorem hdictRead_of_face_eq [CompactSpace M] (hTP : TwoPointCharts I M)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (F : FaceBuildings D J μ) (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (hF : F.face 1 ![a, b] (unaryInputs D a b input) output f.val =
      positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFace mid p q))
    (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) mid output u =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv : stripPoint (D.pairData a b) input mid v =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p))
    (hend : a ≠ b ∨ output.val ≠ input.val) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
      nativeConv F ![a, b] (unaryInputs D a b input) output B seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData a b)
          (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) u.val v.val := by
  rintro seq ⟨w, hw, hconv⟩
  have hF' : F.toFull 1 ![a, b] (unaryInputs D a b input) output B (Sum.inr f) =
      positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFace mid p q) :=
    hF
  rw [hF'] at hconv
  have hseq : (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) =
      fun m ↦ unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb
        (moduliPoint D ![a, b] (unaryInputs D a b input) output (w m)) :=
    funext fun m ↦ congrArg (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb)
      (hw m).symm
  rw [hseq]
  exact moduliBrokenConverges_of_fullConverges_unaryFace hData hTP hU d hLa hLb mid p q u v hu hv w
    hend hconv

/-- **(F4) `hdictRead` for the published face buildings.** For the published assembly
`assembledFaceBuildings D J μ hU stat` (any stationary assignment `stat`) and a face `f` of class
`B` whose underlying codimension-one face is the positive face `unaryFace mid p q`, the
hypothesis `hdictRead` of `Gluing.gluingAtFace_of_stripGluing` holds for the transport
`unaryPolygonStripPoint` and every pair of nonstationary strips `(u, v)` whose classes are the
images of `q` and `p`. -/
theorem hdictRead_assembled [Nonempty (FullBuilding D J)] [CompactSpace M]
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (hf : f.val = Sum.inl (unaryFace mid p q))
    (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) mid output u =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv : stripPoint (D.pairData a b) input mid v =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p))
    (hend : a ≠ b ∨ output.val ≠ input.val) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
      nativeConv (assembledFaceBuildings D J μ hU stat) ![a, b] (unaryInputs D a b input) output B
        seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData a b)
          (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) u.val v.val := by
  refine hdictRead_of_face_eq hData hTP hU d hLa hLb (assembledFaceBuildings D J μ hU stat) f
    mid p q ?_ u v hu hv hend
  change faceMap D J μ hU stat 1 ![a, b] (unaryInputs D a b input) output f.val = _
  rw [hf]
  rfl

/-- **(F4) at every positive face of the published face buildings.** Every face `f` of class `B`
whose underlying codimension-one face is a positive face `pf` has an intermediate chord `mid` and
components `p : input → mid`, `q : mid → output` with `pf = unaryFace mid p q`, and for these the
hypothesis `hdictRead` holds for every pair of nonstationary strips whose classes are the images
of `q` and `p`. -/
theorem exists_hdictRead_assembled [Nonempty (FullBuilding D J)] [CompactSpace M]
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (pf : Floer.V2.PositiveBroken D ![a, b] (unaryInputs D a b input) output)
    (hf : f.val = Sum.inl pf) (hend : a ≠ b ∨ output.val ≠ input.val) :
    ∃ (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
      (q : D.Rigid ![a, b] (unaryInputs D a b mid) output), pf = unaryFace mid p q ∧
      ∀ (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
        (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary}),
        stripPoint (D.pairData a b) mid output u =
          unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb
            (rigidPoint D _ _ _ q) →
        stripPoint (D.pairData a b) input mid v =
          unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb
            (rigidPoint D _ _ _ p) →
        ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
          nativeConv (assembledFaceBuildings D J μ hU stat) ![a, b] (unaryInputs D a b input)
            output B seq (Sum.inr f) →
            ModuliBrokenConverges (D.pairData a b)
              (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m))
              u.val v.val := by
  obtain ⟨mid, p, q, rfl⟩ := exists_unaryFace pf
  exact ⟨mid, p, q, rfl, fun u v hu hv ↦
    hdictRead_assembled hData hTP hU stat d hLa hLb f mid p q hf u v hu hv hend⟩

end General

section Trine

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {form : SmoothTwoForm I₃ TrineProduct} {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I₃ TrineProduct}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O}

/-- **(F4) on the trine product, general face buildings**: only `L a ≠ L b` besides the
structural hypotheses. -/
theorem hdictRead_of_face_eq_trineProduct (hL : L a ≠ L b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (F : FaceBuildings D J μ) (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (hF : F.face 1 ![a, b] (unaryInputs D a b input) output f.val =
      positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFace mid p q))
    (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) mid output u =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv : stripPoint (D.pairData a b) input mid v =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p)) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
      nativeConv F ![a, b] (unaryInputs D a b input) output B seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData a b)
          (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) u.val v.val :=
  hdictRead_of_face_eq hData twoPointCharts_trineProduct hU d hLa hLb F f mid p q hF u v hu hv
    (Or.inl (ne_of_branes_ne hL))

/-- **(F4) on the trine product, published face buildings**: only `L a ≠ L b` besides the
structural hypotheses. -/
theorem hdictRead_assembled_trineProduct [Nonempty (FullBuilding D J)] (hL : L a ≠ L b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (hf : f.val = Sum.inl (unaryFace mid p q))
    (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) mid output u =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv : stripPoint (D.pairData a b) input mid v =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p)) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
      nativeConv (assembledFaceBuildings D J μ hU stat) ![a, b] (unaryInputs D a b input) output B
        seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData a b)
          (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) u.val v.val :=
  hdictRead_assembled hData twoPointCharts_trineProduct hU stat d hLa hLb f mid p q hf u v hu hv
    (Or.inl (ne_of_branes_ne hL))

end Trine

section SphereProduct

variable {Δ : Type} [Fintype Δ] {form : SmoothTwoForm (sphereProductModel Δ) (Δ → UnitSphere)}
  {O : Type} {L : O → Set (Δ → UnitSphere)} {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure (sphereProductModel Δ) (Δ → UnitSphere)}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O}

/-- **(F4) on a sphere product, general face buildings**: only `L a ≠ L b` besides the structural
hypotheses (for the ordinary stages, `Δ = Dart E`, the vertex brane and the stage brane). -/
theorem hdictRead_of_face_eq_sphereProduct (hL : L a ≠ L b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (F : FaceBuildings D J μ) (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (hF : F.face 1 ![a, b] (unaryInputs D a b input) output f.val =
      positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFace mid p q))
    (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) mid output u =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv : stripPoint (D.pairData a b) input mid v =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p)) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
      nativeConv F ![a, b] (unaryInputs D a b input) output B seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData a b)
          (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) u.val v.val :=
  hdictRead_of_face_eq hData (twoPointCharts_sphereProduct Δ) hU d hLa hLb F f mid p q hF u v hu
    hv (Or.inl (ne_of_branes_ne hL))

/-- **(F4) on a sphere product, published face buildings**: only `L a ≠ L b` besides the
structural hypotheses. -/
theorem hdictRead_assembled_sphereProduct [Nonempty (FullBuilding D J)] (hL : L a ≠ L b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (hf : f.val = Sum.inl (unaryFace mid p q))
    (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) mid output u =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv : stripPoint (D.pairData a b) input mid v =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p)) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
      nativeConv (assembledFaceBuildings D J μ hU stat) ![a, b] (unaryInputs D a b input) output B
        seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData a b)
          (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) u.val v.val :=
  hdictRead_assembled hData (twoPointCharts_sphereProduct Δ) hU stat d hLa hLb f mid p q hf u v hu
    hv (Or.inl (ne_of_branes_ne hL))

end SphereProduct

end JainFirst.Unconditional.NativeStripConvergence
