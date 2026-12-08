module

public import JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar
public import JainFirst.Pairwise.NativeTrineCoherentCollar
public import JainFirst.Pairwise.NativeTrineCoherentRecovery
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine

/-!
# Broken-end acceptance for the local trine datum `S`

Blueprint action `strip-gluing--broken-end-acceptance`, family `S = F.data aL`.

`K` is a punctured collar `NativeTrineCoherentCollar.CollarFamily C hδ'` of the coherent local-S correction
family `C` (the chosen collar of `collar-coverage--broken-collar` is the field `.trine` of its
`CommonCollarFamily`). For a member `c` of the complete carrier `TrineHeightBrokenConfigurations Q`
(`c.1` input, `c.2.1` output, `c.2.2.1` middle chord, `c.2.2.2.1 : IsolatedStrip middle output`,
`c.2.2.2.2 : IsolatedStrip input middle`):

* `trineCollarStrip K c t`: the original collar strip at parameter `t`, literally the coherent native recovery
  `C.nativeStrip hδ' c (1 / t)` (`trineCollarStrip_val`), whose class is the collar point `(K.chart c t).val`;
* `stripClassWithLabels_trineCollarStrip`: in every native geometry attached to `Q`, every transported collar
  strip has labelled class the class of the designated broken face of `c` (from the collar's retained class
  addition and the representatives `(A.branches c).left/right` of the two classes of `c`, `.point`);
* `trineClassFibreCollar`: the collar transported through `unaryConfigurationModuliHomeomorph` into the
  one-dimensional stratum of the class fibre; `trineClassFibreCollar_passage`: passage back gives exactly the
  (transported) original collar point;
* `trineRetainedCollar`, `trine_brokenEndAcceptance`: on the retained native geometry
  `NativeRetainedUnaryGeometry.Trine.geometry F aL` (with `Q = F.data aL`), in the class
  `(positiveFaceBuilding … face).class` of the designated broken face, every clause of the record.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Analysis.NativeCoherentBrokenCollar
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.BrokenEndAcceptance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.TrineCoherentCorrections

variable {Q : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData Q δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  {C : TrineCoherentCorrectionFamily A hδ Csl} {hδ' : 0 < δ}

/-! ### The original collar strips -/

section Collar

variable (A) in
/-- The designated output-side representative of a carrier member (`middle → output`), in its class. -/
def trineLeft (c : TrineHeightBrokenConfigurations Q) :
    {w : Strip Q c.2.2.1 c.2.1 // w.Nonstationary} :=
  ⟨(A.branches c).left.representative, (A.branches c).left.nonstationary⟩

variable (A) in
/-- The designated input-side representative of a carrier member (`input → middle`), in its class. -/
def trineRight (c : TrineHeightBrokenConfigurations Q) :
    {w : Strip Q c.1 c.2.2.1 // w.Nonstationary} :=
  ⟨(A.branches c).right.representative, (A.branches c).right.nonstationary⟩

variable (K : NativeTrineCoherentCollar.CollarFamily C hδ') (c : TrineHeightBrokenConfigurations Q)

/-- **The original collar strip** of `c` at parameter `t`: the native representative `K.nativeStrip c t` of the
collar, with its retained nonstationarity. -/
def trineCollarStrip (t : Ioo (0 : ℝ) (1 / K.neck)) : {v : Strip Q c.1 c.2.1 // v.Nonstationary} :=
  ⟨K.nativeStrip c t, K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos t)⟩

/-- The collar strip is literally the coherent native recovery of `C` at neck `1 / t`. -/
theorem trineCollarStrip_val (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (trineCollarStrip K c t).val = C.nativeStrip hδ' c (1 / (t : ℝ))
      (K.original_neck_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le) := rfl

/-- The class of the collar strip is the collar point. -/
theorem trineCollarStrip_stripPoint (t : Ioo (0 : ℝ) (1 / K.neck)) :
    stripPoint Q c.1 c.2.1 (trineCollarStrip K c t) = (K.chart c t).val :=
  (K.chart_eq_stripPoint c t).symm

/-- The quotient curve of the collar strips is an open embedding (it is the collar chart). -/
theorem isOpenEmbedding_trineCollarStrip :
    IsOpenEmbedding (fun t ↦ stripPoint Q c.1 c.2.1 (trineCollarStrip K c t)) := by
  have h : (fun t ↦ stripPoint Q c.1 c.2.1 (trineCollarStrip K c t)) =
      fun t ↦ ((K.chart c t : range _) : StripModuli c.1 c.2.1) :=
    funext (trineCollarStrip_stripPoint K c)
  rw [h]
  exact (K.open_image c).isOpenEmbedding_subtypeVal.comp (K.chart c).isOpenEmbedding

/-- The retained class addition of the collar. -/
theorem trineCollarStrip_polygonClass (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (trineCollarStrip K c t).val.polygonClass =
      (trineLeft A c).val.polygonClass + (trineRight A c).val.polygonClass :=
  K.nativeStrip_class c t

end Collar

/-! ### Any native geometry attached to `Q` -/

section Generic

variable {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := trineProductForm) L} {l₀ l₁ : O}
  (K : NativeTrineCoherentCollar.CollarFamily C hδ') (c : TrineHeightBrokenConfigurations Q)
  (hA : Q = D.pairData l₀ l₁) (h₀ : globalTrine = L l₀) (h₁ : globalEquators = L l₁)
  (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
    ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L l₀)) (hLb : IsClosed (L l₁))

/-- **The class of the collar.** Every transported collar strip of `c` has labelled class the class of the
designated broken face of `c`. -/
theorem stripClassWithLabels_trineCollarStrip (t : Ioo (0 : ℝ) (1 / K.neck)) :
    stripClassWithLabels D l₀ l₁ (nonstationaryTransport hA h₀ h₁ (trineCollarStrip K c t)).val =
      Floer.V2.positiveBrokenClass D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
        (chordTransport hA h₀ h₁ c.2.1)
        (isolatedFace hData d hLa hLb (chordTransport hA h₀ h₁ c.2.2.1)
          (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)) := by
  rw [positiveBrokenClass_isolatedFace hData d hLa hLb _ _
      (nonstationaryTransport hA h₀ h₁ (trineLeft A c)) (nonstationaryTransport hA h₀ h₁ (trineRight A c))
      (stripPoint_nonstationaryTransport hA h₀ h₁ _ _ (A.branches c).left.point)
      (stripPoint_nonstationaryTransport hA h₀ h₁ _ _ (A.branches c).right.point),
    stripClassWithLabels_add _ _ _ (polygonClass_transport_add hA h₀ h₁ _ (trineLeft A c)
      (trineRight A c) (trineCollarStrip_polygonClass K c t)), add_comm]

/-- **The broken end of `c` realized in its native class fibre.** The chosen collar `K` of `c`, transported
through `unaryConfigurationModuliHomeomorph` into the one-dimensional stratum of the class fibre of `B`, the
class of the designated broken face of `c` (`hB` names it). The parameter interval is the collar's own
`Ioo 0 (1 / K.neck)`; the native configuration at `t` is the transported collar strip filled at the mark `d`. -/
def trineClassFibreCollar (B : NativeInterface.RelativeClass L)
    (hB : Floer.V2.positiveBrokenClass D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1)
      (isolatedFace hData d hLa hLb (chordTransport hA h₀ h₁ c.2.2.1)
        (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)) = B) :
    ClassFibreCollar D l₀ l₁ (chordTransport hA h₀ h₁ c.1) (chordTransport hA h₀ h₁ c.2.1) hData d hLa hLb
      B :=
  ClassFibreCollar.ofStrip hData d hLa hLb (1 / K.neck) (one_div_pos.2 K.neck_pos)
    (fun t ↦ nonstationaryTransport hA h₀ h₁ (trineCollarStrip K c t))
    (isOpenEmbedding_stripPoint_transport hA h₀ h₁ _ (isOpenEmbedding_trineCollarStrip K c))
    (fun t ↦ (stripClassWithLabels_trineCollarStrip K c hA h₀ h₁ hData d hLa hLb t).trans hB)

variable (B : NativeInterface.RelativeClass L)
  (hB : Floer.V2.positiveBrokenClass D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
    (chordTransport hA h₀ h₁ c.2.1)
    (isolatedFace hData d hLa hLb (chordTransport hA h₀ h₁ c.2.2.1)
      (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)) = B)

/-- The parameter interval is the collar's own interval. -/
theorem trineClassFibreCollar_radius :
    (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).radius = 1 / K.neck := rfl

/-- The strip at `t` is the transported original collar strip. -/
theorem trineClassFibreCollar_strip (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).strip t =
      nonstationaryTransport hA h₀ h₁ (trineCollarStrip K c t) := rfl

/-- **Represented by the literal coherent recovery.** The native strip read back from the native configuration
at `t` has literally the map of the coherent native recovery `C.nativeStrip hδ' c (1 / t)`. -/
theorem trineClassFibreCollar_native_map (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (unaryConfigurationStrip D l₀ l₁ _ _ hData
        ((trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).native t)).val.map =
      (C.nativeStrip hδ' c (1 / (t : ℝ))
        (K.original_neck_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le)).map :=
  ((trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).native_map t).trans
    (nonstationaryTransport_map hA h₀ h₁ _)

/-- The native configuration at `t` is the transported collar strip filled at the mark `d`. -/
theorem trineClassFibreCollar_native (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).native t =
      unaryConfigurationOfStrip D l₀ l₁ _ _ hData d hLa hLb
        (nonstationaryTransport hA h₀ h₁ (trineCollarStrip K c t)) := rfl

/-- **Passage back to `StripModuli`** gives exactly the original collar point `(K.chart c t).val`, transported
along the attachment of `D`. -/
theorem trineClassFibreCollar_passage (t : Ioo (0 : ℝ) (1 / K.neck)) :
    unaryConfigurationModuliHomeomorph D l₀ l₁ _ _ hData d hLa hLb
        ((trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).chart t).val.val.val =
      stripModuliTransport hA h₀ h₁ c.1 c.2.1 (K.chart c t).val := by
  rw [(trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).passage t,
    ← trineCollarStrip_stripPoint K c t, stripModuliTransport_stripPoint]
  rfl

/-- The collar point at `t` is the transport of the original collar point through the inverse of the published
homeomorphism. -/
theorem trineClassFibreCollar_chart (t : Ioo (0 : ℝ) (1 / K.neck)) :
    ((trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).chart t).val.val.val =
      (unaryConfigurationModuliHomeomorph D l₀ l₁ _ _ hData d hLa hLb).symm
        (stripModuliTransport hA h₀ h₁ c.1 c.2.1 (K.chart c t).val) :=
  (Homeomorph.eq_symm_apply _).2 (trineClassFibreCollar_passage K c hA h₀ h₁ hData d hLa hLb B hB t)

/-- **Consumer form.** The collar points are represented, through `unaryPolygonStripPoint`, by the transported
native representatives of the collar: the hypothesis `hRep` of the published converse
`NativeBreakingFaceParameterLimit.tendsto_trine_collar_parameter_of_nativeConv` for the sequence of collar
points at any parameters. -/
theorem trineClassFibreCollar_unaryPolygonStripPoint (t : Ioo (0 : ℝ) (1 / K.neck)) :
    stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨K.nativeStrip c t, K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos t)⟩) =
      unaryPolygonStripPoint hData d hLa hLb _ _ B
        ((trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).chart t).val :=
  ((trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).unaryPolygonStripPoint_chart t).symm

end Generic

/-! ### The retained native geometry of the local datum -/

section Retained

open JainFirst.Unconditional.NativeRetainedUnaryGeometry

variable {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
  {A₀ : TrineHeightSourceGluingFiniteFamilyData (F.data aL) δ rate}
  {Csl₀ : ∀ b, TrinePhysicalTwoPhaseSlices (A₀.branches b).inverse (A₀.source_data b) hδ}
  {C₀ : TrineCoherentCorrectionFamily A₀ hδ Csl₀}
  (K : NativeTrineCoherentCollar.CollarFamily C₀ hδ') (c : TrineHeightBrokenConfigurations (F.data aL))
  (d : PolygonDomain 1)

variable (F aL) in
/-- The designated broken face of `c` on the retained geometry of the local datum. -/
abbrev trineRetainedFace :
    Floer.V2.PositiveBroken (Trine.geometry F aL) ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.2.1 :=
  isolatedFace (Trine.markedStripData F aL false true) d (Trine.label_closed false)
    (Trine.label_closed true) c.2.2.1 c.2.2.2.1 c.2.2.2.2

/-- **The broken end of `c` on the retained native geometry** of the local datum, in the class fibre of `B`,
the class of the designated broken face (`hB` names it). All attachments are literal (`rfl`). -/
def trineRetainedCollar (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
    (hB : Floer.V2.positiveBrokenClass (Trine.geometry F aL) ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.2.1 (trineRetainedFace F aL c d) = B) :
    ClassFibreCollar (Trine.geometry F aL) false true c.1 c.2.1 (Trine.markedStripData F aL false true) d
      (Trine.label_closed false) (Trine.label_closed true) B :=
  trineClassFibreCollar (D := Trine.geometry F aL) (l₀ := false) (l₁ := true) K c rfl rfl rfl
    (Trine.markedStripData F aL false true) d (Trine.label_closed false) (Trine.label_closed true) B hB

/-- The class of the designated broken face is `positiveFace_class`, for every family `J` of structures. -/
theorem trineRetained_class (J : Bool → SmoothAlmostComplexStructure triangleModel TrineProduct) :
    Floer.V2.positiveBrokenClass (Trine.geometry F aL) ![false, true]
        (unaryInputs (Trine.geometry F aL) false true c.1) c.2.1 (trineRetainedFace F aL c d) =
      (positiveFaceBuilding (Trine.geometry F aL) J ![false, true]
        (unaryInputs (Trine.geometry F aL) false true c.1) c.2.1
        (unaryComponentStable_of_markedStripData (Trine.markedStripData F aL))
        (trineRetainedFace F aL c d)).class (Trine.geometry F aL) J :=
  (positiveFace_class _ _ _ _ _ _ _).symm

/-- The retained quotient homeomorphism reads the same forward map as the published homeomorphism at any
mark. -/
theorem trine_quotientHomeomorph_apply
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (q : (Trine.geometry F aL).Moduli ![false, true]
      (unaryInputs (Trine.geometry F aL) false true input) output) :
    Trine.quotientHomeomorph F aL input output q =
      unaryConfigurationModuliHomeomorph (Trine.geometry F aL) false true input output
        (Trine.markedStripData F aL false true) d (Trine.label_closed false) (Trine.label_closed true) q :=
  homeomorph_apply_mark _ _ _ _ d _ _ q

/-- **Passage back** on the retained geometry: the retained quotient homeomorphism sends the collar point at `t`
to exactly the original collar point `(K.chart c t).val`. -/
theorem trineRetainedCollar_passage (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
    (hB : Floer.V2.positiveBrokenClass (Trine.geometry F aL) ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.2.1 (trineRetainedFace F aL c d) = B)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    Trine.quotientHomeomorph F aL c.1 c.2.1 ((trineRetainedCollar K c d B hB).chart t).val.val.val =
      (K.chart c t).val :=
  (trine_quotientHomeomorph_apply d c.1 c.2.1 _).trans
    (trineClassFibreCollar_passage (D := Trine.geometry F aL) (l₀ := false) (l₁ := true) K c rfl rfl
      rfl _ d _ _ B hB t)

/-- **The action for the local trine datum, on the retained native geometry** `Trine.geometry F aL` (any
structures `J`, any mark `d`). Let `c' := trineRetainedCollar K c d B (trineRetained_class c d J)` with `B` the
class `(positiveFaceBuilding … (trineRetainedFace F aL c d)).class` of the designated broken face of `c`.
Then: the parameter interval of `c'` is the collar's `Ioo 0 (1 / K.neck)`; `c'.chart` is a homeomorphism onto
the open subset `c'.image` of `OneDimensionalPolygons` of class `B`, and an open embedding into it; at every
parameter `t`, the collar point is the image of the original collar point `(K.chart c t).val` under the inverse
of the retained quotient homeomorphism, passage back gives exactly `(K.chart c t).val`, the native
configuration `c'.native t` represents the collar point and its read-back strip (`Trine.toStrip`) is literally
the collar's native representative `K.nativeStrip c t`, which is the coherent native recovery
`C₀.nativeStrip hδ' c (1 / t)`. -/
theorem trine_brokenEndAcceptance (J : Bool → SmoothAlmostComplexStructure triangleModel TrineProduct) :
    (trineRetainedCollar K c d _ (trineRetained_class c d J)).radius = 1 / K.neck ∧
      IsOpen (trineRetainedCollar K c d _ (trineRetained_class c d J)).image ∧
      IsOpenEmbedding (fun t ↦ ((trineRetainedCollar K c d _ (trineRetained_class c d J)).chart t).val) ∧
      ∀ t : Ioo (0 : ℝ) (1 / K.neck),
        ((trineRetainedCollar K c d _ (trineRetained_class c d J)).chart t).val.val.val =
            (Trine.quotientHomeomorph F aL c.1 c.2.1).symm (K.chart c t).val ∧
          Trine.quotientHomeomorph F aL c.1 c.2.1
              ((trineRetainedCollar K c d _ (trineRetained_class c d J)).chart t).val.val.val =
            (K.chart c t).val ∧
          (Trine.geometry F aL).moduliClass ![false, true]
              (unaryInputs (Trine.geometry F aL) false true c.1) c.2.1
              ((trineRetainedCollar K c d _ (trineRetained_class c d J)).chart t).val.val.val =
            (positiveFaceBuilding (Trine.geometry F aL) J ![false, true]
              (unaryInputs (Trine.geometry F aL) false true c.1) c.2.1
              (unaryComponentStable_of_markedStripData (Trine.markedStripData F aL))
              (trineRetainedFace F aL c d)).class (Trine.geometry F aL) J ∧
          moduliPoint (Trine.geometry F aL) ![false, true]
              (unaryInputs (Trine.geometry F aL) false true c.1) c.2.1
              ((trineRetainedCollar K c d _ (trineRetained_class c d J)).native t) =
            ((trineRetainedCollar K c d _ (trineRetained_class c d J)).chart t).val.val.val ∧
          Trine.toStrip F aL c.1 c.2.1
              ((trineRetainedCollar K c d _ (trineRetained_class c d J)).native t) =
            ⟨K.nativeStrip c t, K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos t)⟩ ∧
          K.nativeStrip c t = C₀.nativeStrip hδ' c (1 / (t : ℝ))
            (K.original_neck_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le) :=
  ⟨rfl, (trineRetainedCollar K c d _ (trineRetained_class c d J)).isOpen_image,
    (trineRetainedCollar K c d _ (trineRetained_class c d J)).isOpenEmbedding_chart, fun t ↦
    ⟨(Homeomorph.eq_symm_apply _).2 (trineRetainedCollar_passage K c d _ _ t),
      trineRetainedCollar_passage K c d _ _ t,
      (trineRetainedCollar K c d _ (trineRetained_class c d J)).moduliClass_chart t,
      (trineRetainedCollar K c d _ (trineRetained_class c d J)).native_moduliPoint t,
      (trineRetainedCollar K c d _ (trineRetained_class c d J)).native_strip t, rfl⟩⟩

end Retained

end JainFirst.Unconditional.BrokenEndAcceptance
