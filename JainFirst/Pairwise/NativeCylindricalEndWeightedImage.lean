module

public import JainFirst.Pairwise.NativeCylindricalEndCoefficients
public import JainFirst.Pairwise.HamiltonianImageNativeCounts
public import JainFirst.Pairwise.NativeGraphStrips
public import JainFirst.Pairwise.NativeStageClosedArea
import all JainFirst.Pairwise.ClockedSquareCoefficientGauge
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Pairwise.HamiltonianImageStripCarriers
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! Weighted carrier transport on the actual enlarged end family.
All original members use ONE chosen global integral evaluation. The image
members use ONE evaluation on the same labels with only the lower vertex moved.
A clocked-square gauge compares these actual choices, so no equality of opaque
mixed normalizations is assumed. The selected-height wrapper retains every
prescribed reference J, and chooses the height only once. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "T" => ChordInterval
local notation "Q" => ChordInterval × ChordInterval
variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "L" => nativeTraceEndLabels G hR hsmall e
local notation "U(" i ")" => nativeTraceEndUpperSupport hR hsmall e i

/-- The two sides of each original pair keep their identities in the common family. -/
def nativeTraceEndPairLabels (i : Finset E × Bool) : Bool → Option (Finset E × Bool) :=
  Bool.rec none (some i)

theorem nativeTraceEndPairLabels_mapsTo (i : Finset E × Bool) (b : Bool) :
    MapsTo (𝟙 (TopCat.of (Ambient E)))
      (stripLabels G.vertexConstraint U(i) b) (L (nativeTraceEndPairLabels i b)) := by
  cases b <;> exact fun _ hx ↦ hx

def nativeTraceEndPairClassMap (i : Finset E × Bool) :
    PolygonClass (TopCat.of (Ambient E)) (stripLabels G.vertexConstraint U(i)) ⟶
      PolygonClass (TopCat.of (Ambient E)) L :=
  PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E))
    (stripLabels G.vertexConstraint U(i)) L
    (𝟙 (TopCat.of (Ambient E))) (nativeTraceEndPairLabels i)
    (nativeTraceEndPairLabels_mapsTo G hR hsmall e i)

/-- Evaluation on a genuine original unparametrized strip uses the single global choice. -/
def nativeTraceEndModuliEvaluation
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord P G.vertexConstraint U(i)} (q : StripModuli x y) : E → ℤ :=
  nativeTraceEndPolygonDegrees G φ hR hsmall e
    (nativeTraceEndPairClassMap G hR hsmall e i q.polygonClass)

local notation "hP(" A ")" => chordTimeOneHomeomorph (I := Iₛ) (form := σ) A hω
local notation "HP(" A ")" => chordTimeOneHomotopic (I := Iₛ) (form := σ) A hω
local notation "K(" A ")" => nativeTraceEndImageLabels G hR hsmall e hP(A)

/-- Only the lower side changes its actual support in the final frame. -/
theorem nativeTraceEndImagePairLabels_mapsTo
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool) (b : Bool) :
    MapsTo (𝟙 (TopCat.of (Ambient E)))
      (stripLabels (chordFinalLower (I := Iₛ) P G.vertexConstraint) U(i) b)
      (K(P) (nativeTraceEndPairLabels i b)) := by
  cases b <;> exact fun _ hx ↦ hx

def nativeTraceEndImagePairClassMap
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool) :
    PolygonClass (TopCat.of (Ambient E))
      (stripLabels (chordFinalLower (I := Iₛ) P G.vertexConstraint) U(i)) ⟶
      PolygonClass (TopCat.of (Ambient E)) K(P) :=
  PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E))
    (stripLabels (chordFinalLower (I := Iₛ) P G.vertexConstraint) U(i)) K(P)
    (𝟙 (TopCat.of (Ambient E))) (nativeTraceEndPairLabels i)
    (nativeTraceEndImagePairLabels_mapsTo G hR hsmall e (P := P) i)

def nativeTraceEndImageModuliEvaluation
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord P G.vertexConstraint U(i)}
    (q : StripModuli (chordFinalFrameChord (I := Iₛ) P hω x)
      (chordFinalFrameChord (I := Iₛ) P hω y)) : E → ℤ :=
  nativeTraceEndImagePolygonDegrees G φ hR hsmall e hP(P) HP(P)
    (nativeTraceEndImagePairClassMap G hR hsmall e (P := P) i q.polygonClass)

/-- Boundary clocks for the entire labelled family. -/
def nativeTraceEndBoundaryClock : Option (Finset E × Bool) → T
  | none => 0
  | some _ => 1

/-- The literal time-to-final flow, not a separately chosen map of squares. -/
def nativeTraceEndClockedMap
    (P : StripData (I := Iₛ) (M := Ambient E) σ) : C(T × Ambient E, Ambient E) where
  toFun p := chordFlow (I := Iₛ) (form := σ) P p.1.val 1 p.2
  continuous_toFun :=
    (chordFlow_contMDiff (I := Iₛ) (form := σ) P (hω).isNondegenerate).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)

theorem nativeTraceEndClockedMap_mapsTo
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (j : Option (Finset E × Bool))
    (x : Ambient E) (hx : x ∈ L j) :
    nativeTraceEndClockedMap (P := P) (nativeTraceEndBoundaryClock j,x) ∈ K(P) j := by
  cases j with
  | none => exact ⟨x,hx,rfl⟩
  | some i =>
    change chordFlow P 1 1 x ∈ U(i)
    simpa only [chordFlow_self, nativeTraceEndLabels] using hx

/-- One actual endpoint gauge compares the two chosen GLOBAL evaluations.
No wanted gauge, cochain normalization or strip-space equivalence is a premise. -/
theorem exists_nativeTraceEndGlobal_endpoint_gauge
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool) :
    ∃ gauge : HamiltonianChord P G.vertexConstraint U(i) → (E → ℤ),
      ∀ {x y : HamiltonianChord P G.vertexConstraint U(i)} (u : Strip P x y),
        nativeTraceEndImagePolygonDegrees G φ hR hsmall e hP(P) HP(P)
          (nativeTraceEndImagePairClassMap G hR hsmall e (P := P) i
            (chordFinalFrameStrip (I := Iₛ) (P := P) hω u).polygonClass) -
        nativeTraceEndPolygonDegrees G φ hR hsmall e
          (nativeTraceEndPairClassMap G hR hsmall e i u.polygonClass) =
        gauge x - gauge y := by
  let : SimplyConnectedSpace (Ambient E) := NativeStageArea.compactStageAmbient_simplyConnected (E := E)
  let τ : Option (Finset E × Bool) → T := nativeTraceEndBoundaryClock
  let f := nativeTraceEndClockedMap (P := P)
  have hf (j : Option (Finset E × Bool)) (x : Ambient E) (hx : x ∈ L j) :
      f (τ j,x) ∈ K(P) j := nativeTraceEndClockedMap_mapsTo G hR hsmall e (P := P) j x hx
  let old := nativeTraceEndPolygonDegrees G φ hR hsmall e
  let new := nativeTraceEndImagePolygonDegrees G φ hR hsmall e hP(P) HP(P)
  have hdisc (j : Option (Finset E × Bool))
      (d : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E)) (L j)).singularHomology Zₘ 2)) :
      new (PolygonClass.disc (X := TopCat.of (Ambient E)) K(P) j (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := L j) (B' := K(P) j) (clockedSlice τ f j)
          (clockedSlice_mapsTo τ L id K(P) id f hf j)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of (Ambient E)) L j d) := by
    unfold old new
    rw [nativeTraceEndImagePolygonDegrees_disc, nativeTraceEndPolygonDegrees_disc]
    cases j with
    | none =>
      let iso := CoefficientTransport.imagePairIso G.vertexConstraint hP(P)
      have he : TopPair.ofSubsetMap (B := L none) (B' := K(P) none)
          (clockedSlice τ f none) (clockedSlice_mapsTo τ L id K(P) id f hf none) = iso.hom := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, CoefficientTransport.imagePairIso_hom_fst]
        apply TopCat.ext
        intro x
        change chordFlow P 0 1 x = chordFlow P 0 1 x
        rfl
      rw [he]
      change (CoefficientTransport.imageBrane G.vertexConstraint hP(P) HP(P) (branes G φ none)).evaluate
        (TopPair.singularHomologyMap iso.hom Zₘ 2 d) = (branes G φ none).evaluate d
      rw [CoefficientTransport.imageBrane_evaluate]
      apply congrArg (branes G φ none).evaluate
      change (TopPair.singularHomologyMap iso.hom Zₘ 2 ≫
        TopPair.singularHomologyMap iso.inv Zₘ 2) d = d
      rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
        TopPair.singularHomologyMap_id, ModuleCat.id_apply]
    | some j =>
      have he : TopPair.ofSubsetMap (B := L (some j)) (B' := K(P) (some j))
          (clockedSlice τ f (some j))
          (clockedSlice_mapsTo τ L id K(P) id f hf (some j)) =
          𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) U(j)) := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
        apply TopCat.ext
        intro x
        erw [TopCat.id_app]
        change chordFlow P 1 1 x = x
        exact chordFlow_self P 1 x
      rw [he]
      change (nativeTraceEndUpperBrane G φ hR hsmall e j).evaluate
        (TopPair.singularHomologyMap (𝟙 _) Zₘ 2 d) = _
      rw [TopPair.singularHomologyMap_id, ModuleCat.id_apply]
      rfl
  let x₀ : Ambient E := Classical.choice inferInstance
  obtain ⟨gauge,hg⟩ := exists_clockedSquare_endpoint_gauge τ L id K(P) id f hf
    none (some i) rfl rfl x₀ old new hdisc
    (fun x : HamiltonianChord P G.vertexConstraint U(i) ↦ x.val)
    (fun x ↦ x.property.1) (fun x ↦ x.property.2.1)
  refine ⟨gauge,fun {x y} u ↦ ?_⟩
  have h := hg x y u.map u.atLower u.atUpper
    (ContinuousMap.ext u.atInput) (ContinuousMap.ext u.atOutput)
  rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
  unfold nativeTraceEndPairClassMap nativeTraceEndImagePairClassMap
  rw [signedSquareClass_map, signedSquareClass_map]
  exact h

/-- The actual gauge, fixed before a representative in each quotient is chosen. -/
def nativeTraceEndGlobalGauge
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool) :
    HamiltonianChord P G.vertexConstraint U(i) → (E → ℤ) :=
  (exists_nativeTraceEndGlobal_endpoint_gauge G φ hR hsmall e (P := P) i).choose

/-- The global comparison holds at EVERY complete native translation orbit. -/
theorem nativeTraceEndGlobalModuli_evaluation
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord P G.vertexConstraint U(i)} (q : StripModuli x y) :
    nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i
        (chordFinalFrameModuliHomeomorph (I := Iₛ) (P := P) hω q) -
      nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q =
        nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i x -
        nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i y := by
  induction q using Quotient.inductionOn with
  | h u =>
    rw [chordFinalFrameModuliHomeomorph_mk]
    exact (exists_nativeTraceEndGlobal_endpoint_gauge G φ hR hsmall e (P := P) i).choose_spec u.val

/-- The same identity is on the WHOLE isolated carrier, with no index filter
and no Fintype or total finiteness hypothesis. -/
theorem nativeTraceEndGlobalIsolated_evaluation
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord P G.vertexConstraint U(i)} (q : SplitProduct.IsolatedStrip x y) :
    nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i
        (chordFinalFrameIsolatedHomeomorph (I := Iₛ) (P := P) hω q).val -
      nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q.val =
        nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i x -
        nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i y :=
  nativeTraceEndGlobalModuli_evaluation G φ hR hsmall e (P := P) i q.val

/-- Equality of actual time-one maps makes the entire chosen image evaluation
coherent, including its mixed normalization (the homotopy argument is a proof). -/
theorem nativeTraceEndImagePolygonDegrees_homeomorph_congr
    {h₀ h₁ : Ambient E ≃ₜ Ambient E}
    (H₀ : ContinuousMap.Homotopic (ContinuousMap.id (Ambient E)) (h₀ : C(Ambient E,Ambient E)))
    (H₁ : ContinuousMap.Homotopic (ContinuousMap.id (Ambient E)) (h₁ : C(Ambient E,Ambient E)))
    (hh : h₀ = h₁) :
    HEq (nativeTraceEndImagePolygonDegrees G φ hR hsmall e h₀ H₀)
      (nativeTraceEndImagePolygonDegrees G φ hR hsmall e h₁ H₁) := by
  subst h₁
  rfl

variable [Fintype V]

/-- One height and its complete coefficient/carrier attachment serve the actual
family. Each reference J remains its own true nonlinear equation. -/
theorem exists_nativeTraceEnds_sameDatum_weightedImage
    (reference : Finset E × Bool → StripData (I := Iₛ) (M := Ambient E) σ) :
    ∃ a : Dart E → Vec3,
      (∀ i, (sphereHeightStripData (reference i) a).complexStructure =
        (reference i).complexStructure) ∧
      (∀ i j, chordTimeOneHomeomorph (I := Iₛ) (sphereHeightStripData (reference i) a) hω =
        chordTimeOneHomeomorph (I := Iₛ) (sphereHeightStripData (reference j) a) hω) ∧
      (∀ i, Finite (HamiltonianChord (sphereHeightStripData (reference i) a)
        G.vertexConstraint U(i))) ∧
      ∀ i, ∃ gauge : HamiltonianChord (sphereHeightStripData (reference i) a)
          G.vertexConstraint U(i) → (E → ℤ),
        ∀ {x y : HamiltonianChord (sphereHeightStripData (reference i) a)
            G.vertexConstraint U(i)} (q : StripModuli x y),
          nativeTraceEndImageModuliEvaluation G φ hR hsmall e
              (P := sphereHeightStripData (reference i) a) i
              (chordFinalFrameModuliHomeomorph (I := Iₛ)
                (P := sphereHeightStripData (reference i) a) hω q) -
            nativeTraceEndModuliEvaluation G φ hR hsmall e
              (P := sphereHeightStripData (reference i) a) i q =
            gauge x - gauge y := by
  obtain ⟨a,hJ,hFlow,_,hFinite⟩ :=
    exists_nativeTraceEnds_simultaneous_finite_chords_prescribedReferences G φ hR hsmall e reference
  refine ⟨a,hJ,?_,?_,?_⟩
  · intro i j
    apply Homeomorph.ext
    intro x
    change chordFlow (sphereHeightStripData (reference i) a) 0 1 x =
      chordFlow (sphereHeightStripData (reference j) a) 0 1 x
    exact hFlow i j 0 1 x
  · intro i
    rw [nativeTraceEndUpperSupport_eq_range]
    exact hFinite i
  · intro i
    refine ⟨nativeTraceEndGlobalGauge G φ hR hsmall e
      (P := sphereHeightStripData (reference i) a) i,?_⟩
    intro x y q
    exact nativeTraceEndGlobalModuli_evaluation G φ hR hsmall e
      (P := sphereHeightStripData (reference i) a) i q

end JainFirst.Pairwise.GraphCoefficients
