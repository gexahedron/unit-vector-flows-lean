module

public import JainFirst.Unconditional.BrokenCollarFullConvergence.Neck
public import JainFirst.Pairwise.NativeTrineCoherentCollar
public import JainFirst.Pairwise.NativeTrineCoherentConvergence
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Unconditional.NativeStripConvergence.Dictionary
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.NativeInterface.V2.UnaryConfigurationFill
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.Floer.StripClassCore

/-!
# Broken-collar full convergence on the local trine datum `S`

Blueprint action `collar-coverage--broken-collar-full-convergence`, local datum `S = F.data a`.

`C` is the coherent local-S correction family (`TrineCoherentCorrectionFamily A hδ Csl`) and `K`
the published punctured collar of that same family (`NativeTrineCoherentCollar.CollarFamily C hδ'`).
For a member `c` of the complete carrier `TrineHeightBrokenConfigurations (F.data a)` the collar
point at parameter `t` is represented by the native recovery `K.nativeStrip c t` of `C` at neck
`1 / t`; the two components are the original representatives `(A.branches c).left.representative`
and `(A.branches c).right.representative` of the two isolated classes of `c`.

* `fullConverges_trine_collar`: for a native geometry `D` attached to `F.data a` (the attachment
  equalities of the published converse `tendsto_trine_collar_parameter_of_nativeConv`) and every
  parameter sequence `t m → 0`, native configurations whose native strips are these recoveries
  `FullConverge` to the published face building of `c`.
* `nativeConv_trine_collar`: the consumer form with `assembledFaceBuildings`.
* `fullConverges_retained_trine`: on the retained geometry
  `NativeRetainedUnaryGeometry.Trine.geometry F a`, with the face building identified with the
  two-level strip chain of the orbit representatives.

The jet input `TrineCoherentCorrectionFamily.physicalJets` requires the positivity `0 < rate` of the
original rate; it is part of the original selection (the collar constructor
`NativeTrineCoherentCollar.exists_collarFamily` takes the same hypothesis) and is kept as the
hypothesis `hRate`.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.BrokenCollarFullConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 240000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.TrineCoherentCorrections

variable {ε rate δ : ℝ} {F : TrineKleinHilbertHeightFamily ε} {a : JainFirst.Analysis.HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ} {hδ' : 0 < δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  {C : TrineCoherentCorrectionFamily A hδ Csl}

variable (A) in
/-- The original left representative of a carrier member (`middle → output`), in its class. -/
def trineLeft (c : TrineHeightBrokenConfigurations (F.data a)) :
    {w : Strip (F.data a) c.2.2.1 c.2.1 // w.Nonstationary} :=
  ⟨(A.branches c).left.representative, (A.branches c).left.nonstationary⟩

variable (A) in
/-- The original right representative of a carrier member (`input → middle`), in its class. -/
def trineRight (c : TrineHeightBrokenConfigurations (F.data a)) :
    {w : Strip (F.data a) c.1 c.2.2.1 // w.Nonstationary} :=
  ⟨(A.branches c).right.representative, (A.branches c).right.nonstationary⟩

section Generic

variable {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := trineProductForm) L}
  {J : O → SmoothAlmostComplexStructure I₃ TrineProduct}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

/-- **Local S: collar parameter tending to zero gives full convergence.**

For a native geometry `D` attached to the local datum (`F.data a = D.pairData l₀ l₁`,
`globalTrine = L l₀`, `globalEquators = L l₁`) with explicit unary strip data at `(l₀, l₁)`, every
member `c` of the complete carrier, every sequence `t m → 0` of parameters of the collar `K` of the
coherent family `C`, and every sequence of native configurations whose native strips are the
recoveries `K.nativeStrip c (t m)` of `C` at neck `1 / t m`: the configurations `FullConverge` to
the published face building of the transported member. -/
theorem fullConverges_trine_collar (hA : F.data a = D.pairData l₀ l₁)
    (h₀ : globalTrine = L l₀) (h₁ : globalEquators = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1)
    (c : TrineHeightBrokenConfigurations (F.data a))
    (K : NativeTrineCoherentCollar.CollarFamily C hδ') (hRate : 0 < rate)
    (ts : ℕ → Ioo (0 : ℝ) (1 / K.neck)) (hts : Tendsto (fun m ↦ (ts m).val) atTop (𝓝 0))
    (u : ℕ → D.Configurations ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1))
    (hu : ∀ m, (unaryConfigurationStrip D l₀ l₁ _ _ hData (u m)).val.map =
      (K.nativeStrip c (ts m)).map) :
    FullConverges D J ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1) u
      (positiveFaceBuilding D J ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
        (chordTransport hA h₀ h₁ c.2.1) hU
        (isolatedFace hData d (h₀ ▸ isClosed_globalTrine) (h₁ ▸ isClosed_globalEquators)
          (chordTransport hA h₀ h₁ c.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.1)
          (isolatedTransport hA h₀ h₁ c.2.2.2.2))) := by
  let R : ℕ → ℝ := fun m ↦ ((reciprocalNeckHomeomorph K.neck_pos (ts m) : Ioi K.neck) : ℝ)
  have hNeck : ∀ m, C.neck ≤ R m := fun m ↦
    K.original_neck_le.trans (reciprocalNeckHomeomorph K.neck_pos (ts m)).property.le
  have hR : Tendsto R atTop atTop := tendsto_reciprocalNeck K.neck_pos ts hts
  obtain ⟨jL, jR⟩ := C.physicalJets hRate hδ' c R hR hNeck
  let w : ℕ → {v : Strip (F.data a) c.1 c.2.1 // v.Nonstationary} := fun m ↦
    ⟨K.nativeStrip c (ts m), K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos (ts m))⟩
  refine fullConverges_isolatedFace_of_chartJets hData twoPointCharts_trineProduct hU d
    (h₀ ▸ isClosed_globalTrine) (h₁ ▸ isClosed_globalEquators)
    (chordTransport hA h₀ h₁ c.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.1)
    (isolatedTransport hA h₀ h₁ c.2.2.2.2)
    (nonstationaryTransport hA h₀ h₁ (trineLeft A c)) (nonstationaryTransport hA h₀ h₁ (trineRight A c))
    (stripPoint_nonstationaryTransport hA h₀ h₁ _ _ (A.branches c).left.point)
    (stripPoint_nonstationaryTransport hA h₀ h₁ _ _ (A.branches c).right.point)
    (fun m ↦ (nonstationaryTransport hA h₀ h₁ (w m)).val) R hR ?_ ?_ ?_ ?_ u
    (fun m ↦ (hu m).trans (nonstationaryTransport_map hA h₀ h₁ (w m)).symm)
  · have e1 : (fun m (z : ℝ × ℝ) ↦
          stripMap (nonstationaryTransport hA h₀ h₁ (w m)).val.map (z.1 - R m, z.2)) =
        fun m (z : ℝ × ℝ) ↦ stripMap (C.nativeStrip hδ' c (R m) (hNeck m)).map (z.1 - R m, z.2) := by
      funext m z
      rw [nonstationaryTransport_map]
      rfl
    have e2 : stripMap (nonstationaryTransport hA h₀ h₁ (trineLeft A c)).val.map =
        stripMap (A.branches c).left.representative.map := by
      rw [nonstationaryTransport_map]
      rfl
    rw [e1, e2]
    exact jL
  · have e1 : (fun m (z : ℝ × ℝ) ↦
          stripMap (nonstationaryTransport hA h₀ h₁ (w m)).val.map (z.1 + R m, z.2)) =
        fun m (z : ℝ × ℝ) ↦ stripMap (C.nativeStrip hδ' c (R m) (hNeck m)).map (z.1 + R m, z.2) := by
      funext m z
      rw [nonstationaryTransport_map]
      rfl
    have e2 : stripMap (nonstationaryTransport hA h₀ h₁ (trineRight A c)).val.map =
        stripMap (A.branches c).right.representative.map := by
      rw [nonstationaryTransport_map]
      rfl
    rw [e1, e2]
    exact jR
  · have hE : (fun m ↦ (nonstationaryTransport hA h₀ h₁ (w m)).val.energy) = fun _ ↦
        (nonstationaryTransport hA h₀ h₁ (trineLeft A c)).val.energy +
          (nonstationaryTransport hA h₀ h₁ (trineRight A c)).val.energy := by
      funext m
      rw [nonstationaryTransport_energy, nonstationaryTransport_energy,
        nonstationaryTransport_energy]
      change (K.nativeStrip c (ts m)).energy =
        (A.branches c).left.representative.energy + (A.branches c).right.representative.energy
      rw [K.nativeStrip_energy c (ts m), (A.branches c).left.energy, (A.branches c).right.energy]
    rw [hE]
    exact tendsto_const_nhds
  · exact Eventually.of_forall fun m ↦ nonstationaryTransport_polygonClass_add hA h₀ h₁ (w m)
      (trineLeft A c) (trineRight A c) (K.nativeStrip_class c (ts m))

/-- **Local S, consumer form.** For the published face buildings
`assembledFaceBuildings D J μ hU stat`, a face `f` of class `B` whose codimension-one face is the
face of the transported member `c`, and every sequence of one-dimensional native polygons
representing the collar points at parameters `t m → 0` (the hypothesis `hRep` of the published
converse `tendsto_trine_collar_parameter_of_nativeConv`), the sequence converges natively to `f`. -/
theorem nativeConv_trine_collar [Nonempty (FullBuilding D J)]
    (hA : F.data a = D.pairData l₀ l₁) (h₀ : globalTrine = L l₀) (h₁ : globalEquators = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (c : TrineHeightBrokenConfigurations (F.data a))
    {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1) B)
    (hf : f.val = Sum.inl (isolatedFace hData d (h₀ ▸ isClosed_globalTrine)
      (h₁ ▸ isClosed_globalEquators) (chordTransport hA h₀ h₁ c.2.2.1)
      (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)))
    (K : NativeTrineCoherentCollar.CollarFamily C hδ') (hRate : 0 < rate)
    (seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B)
    (ts : ℕ → Ioo (0 : ℝ) (1 / K.neck))
    (hRep : ∀ n, stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨K.nativeStrip c (ts n), K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos (ts n))⟩) =
        unaryPolygonStripPoint hData d (h₀ ▸ isClosed_globalTrine) (h₁ ▸ isClosed_globalEquators)
          _ _ B (seq n))
    (hts : Tendsto (fun n ↦ (ts n).val) atTop (𝓝 (0 : ℝ))) :
    nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1) B seq (Sum.inr f) := by
  have hLa : IsClosed (L l₀) := h₀ ▸ isClosed_globalTrine
  have hLb : IsClosed (L l₁) := h₁ ▸ isClosed_globalEquators
  let w : ℕ → {v : Strip (D.pairData l₀ l₁) (chordTransport hA h₀ h₁ c.1)
      (chordTransport hA h₀ h₁ c.2.1) // v.Nonstationary} := fun n ↦
    nonstationaryTransport hA h₀ h₁
      ⟨K.nativeStrip c (ts n), K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos (ts n))⟩
  let u : ℕ → D.Configurations ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) :=
    fun n ↦ unaryConfigurationOfStrip D l₀ l₁ _ _ hData d hLa hLb (w n)
  have hmap (n : ℕ) : (unaryConfigurationStrip D l₀ l₁ _ _ hData (u n)).val.map = (w n).val.map :=
    unaryConfigurationStrip_ofStrip_map D l₀ l₁ _ _ hData d hLa hLb (w n)
  refine ⟨u, fun n ↦ ?_, ?_⟩
  · apply (unaryConfigurationModuliHomeomorph D l₀ l₁ _ _ hData d hLa hLb).injective
    rw [← stripPoint_unaryConfigurationStrip hData _ _ d hLa hLb (u n)]
    exact (stripPoint_eq_of_map_eq (hmap n)).trans (hRep n)
  · have hF : (assembledFaceBuildings D J μ hU stat).toFull 1 ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1)
        B (Sum.inr f) =
        positiveFaceBuilding D J ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
          (chordTransport hA h₀ h₁ c.2.1) hU
          (isolatedFace hData d (h₀ ▸ isClosed_globalTrine) (h₁ ▸ isClosed_globalEquators)
            (chordTransport hA h₀ h₁ c.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.1)
            (isolatedTransport hA h₀ h₁ c.2.2.2.2)) := by
      change faceMap D J μ hU stat 1 ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1)
        f.val = _
      rw [hf]
      rfl
    rw [hF]
    exact fullConverges_trine_collar hA h₀ h₁ hData hU d c K hRate ts hts u
      (fun n ↦ (hmap n).trans (nonstationaryTransport_map hA h₀ h₁ _))

end Generic

section Retained

/-- **The native configuration of a collar point** on the retained local geometry
`NativeRetainedUnaryGeometry.Trine.geometry F a`: the native recovery `K.nativeStrip c t` of the
coherent family at neck `1 / t`, filled at the mark `d`. -/
def trineCollarConfiguration (c : TrineHeightBrokenConfigurations (F.data a)) (d : PolygonDomain 1)
    (K : NativeTrineCoherentCollar.CollarFamily C hδ') (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (NativeRetainedUnaryGeometry.Trine.geometry F a).Configurations ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F a) false true c.1) c.2.1 :=
  unaryConfigurationOfStrip (NativeRetainedUnaryGeometry.Trine.geometry F a) false true c.1 c.2.1
    (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true) d
    (NativeRetainedUnaryGeometry.Trine.label_closed false)
    (NativeRetainedUnaryGeometry.Trine.label_closed true)
    ⟨K.nativeStrip c t, K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos t)⟩

/-- The native strip of the configuration of a collar point is the coherent recovery itself. -/
theorem trineCollarConfiguration_map (c : TrineHeightBrokenConfigurations (F.data a))
    (d : PolygonDomain 1) (K : NativeTrineCoherentCollar.CollarFamily C hδ')
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (unaryConfigurationStrip (NativeRetainedUnaryGeometry.Trine.geometry F a) false true c.1 c.2.1
      (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true)
      (trineCollarConfiguration c d K t)).val.map = (K.nativeStrip c t).map :=
  unaryConfigurationStrip_ofStrip_map (NativeRetainedUnaryGeometry.Trine.geometry F a) false true
    c.1 c.2.1 (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true) d
    (NativeRetainedUnaryGeometry.Trine.label_closed false)
    (NativeRetainedUnaryGeometry.Trine.label_closed true)
    ⟨K.nativeStrip c t, K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos t)⟩

/-- **The action on the retained local geometry.** For every member `c` of the complete local
carrier, every parameter sequence `t m → 0` of the collar `K` of the coherent family `C`, any
structures `J` and marks `d`, `d'`: the native configurations `trineCollarConfiguration c d' K (t m)`
of the collar points (the recoveries of `C` at neck `1 / t m`) `FullConverge` to the published face
building of `c`, and that building is the class of the two-level strip chain
`![c.2.1, c.2.2.1, c.1]` whose levels are the orbit representatives of the two classes of `c`. -/
theorem fullConverges_retained_trine (c : TrineHeightBrokenConfigurations (F.data a))
    (J : Bool → SmoothAlmostComplexStructure I₃ TrineProduct) (d d' : PolygonDomain 1)
    (K : NativeTrineCoherentCollar.CollarFamily C hδ') (hRate : 0 < rate)
    (ts : ℕ → Ioo (0 : ℝ) (1 / K.neck)) (hts : Tendsto (fun m ↦ (ts m).val) atTop (𝓝 0)) :
    FullConverges (NativeRetainedUnaryGeometry.Trine.geometry F a) J ![false, true]
        (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F a) false true c.1) c.2.1
        (fun m ↦ trineCollarConfiguration c d' K (ts m))
        (positiveFaceBuilding (NativeRetainedUnaryGeometry.Trine.geometry F a) J ![false, true]
          (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F a) false true c.1) c.2.1
          (unaryComponentStable_of_markedStripData
            (NativeRetainedUnaryGeometry.Trine.markedStripData F a))
          (isolatedFace (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true) d
            (NativeRetainedUnaryGeometry.Trine.label_closed false)
            (NativeRetainedUnaryGeometry.Trine.label_closed true)
            c.2.2.1 c.2.2.2.1 c.2.2.2.2)) ∧
      positiveFaceBuilding (NativeRetainedUnaryGeometry.Trine.geometry F a) J ![false, true]
          (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F a) false true c.1) c.2.1
          (unaryComponentStable_of_markedStripData
            (NativeRetainedUnaryGeometry.Trine.markedStripData F a))
          (isolatedFace (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true) d
            (NativeRetainedUnaryGeometry.Trine.label_closed false)
            (NativeRetainedUnaryGeometry.Trine.label_closed true)
            c.2.2.1 c.2.2.2.1 c.2.2.2.2) =
        Quotient.mk _ (stripChainBuilding (NativeRetainedUnaryGeometry.Trine.geometry F a) J
          (unaryComponentStable_of_markedStripData
            (NativeRetainedUnaryGeometry.Trine.markedStripData F a))
          (a := false) (b := true) (N := 1) ![c.2.1, c.2.2.1, c.1]
          (faceLevels
            (orbitRep _ (rigidPoint _ _ _ _ (rigidOfIsolated
              (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true) d
              (NativeRetainedUnaryGeometry.Trine.label_closed false)
              (NativeRetainedUnaryGeometry.Trine.label_closed true) c.2.2.2.1)))
            (orbitRep _ (rigidPoint _ _ _ _ (rigidOfIsolated
              (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true) d
              (NativeRetainedUnaryGeometry.Trine.label_closed false)
              (NativeRetainedUnaryGeometry.Trine.label_closed true) c.2.2.2.2))))) :=
  ⟨fullConverges_trine_collar (D := NativeRetainedUnaryGeometry.Trine.geometry F a)
      (l₀ := false) (l₁ := true) rfl rfl rfl
      (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true)
      (unaryComponentStable_of_markedStripData
        (NativeRetainedUnaryGeometry.Trine.markedStripData F a)) d c K hRate ts hts _
      (fun m ↦ trineCollarConfiguration_map c d' K (ts m)),
    positiveFaceBuilding_unaryFace _ _ _ _ _ _⟩

end Retained

end JainFirst.Unconditional.BrokenCollarFullConvergence
