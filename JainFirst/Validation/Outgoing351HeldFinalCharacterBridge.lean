module

public import JainFirst.Pairwise.NativeCylindricalEndWeightedImage
public import JainFirst.Pairwise.ClockedSquareCoefficientGauge
import all JainFirst.Pairwise.ClockedSquareCoefficientGauge

/-!
Only the already held cylindrical time-to-final flow acts in this module.
The input chords can be those of a different physical Hamiltonian already
transported by #353. The original upper trace character is unchanged
because this second coordinate change is the identity at time one.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 CoefficientTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "T" => ChordInterval
local notation "Q" => T × T

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "Old" => nativeTraceEndLabels G hR hsmall e
local notation "U(" i ")" => nativeTraceEndUpperSupport hR hsmall e i
local notation "hC(" A ")" => chordTimeOneHomeomorph (I := Iₛ) (form := σ) A hω
local notation "HC(" A ")" => chordTimeOneHomotopic (I := Iₛ) (form := σ) A hω
local notation "New(" A ")" => nativeTraceEndImageLabels G hR hsmall e hC(A)

variable (C : StripData (I := Iₛ) (M := Ambient E) σ)

def heldFinalMapDegreeDifference (i : Finset E × Bool)
    (u : C(Q, Ambient E))
    (h₀ : ∀ r, u (r, 0) ∈ G.vertexConstraint)
    (h₁ : ∀ r, u (r, 1) ∈ U(i)) : E → ℤ :=
  let τ : Option (Finset E × Bool) → T := nativeTraceEndBoundaryClock
  let f := nativeTraceEndClockedMap (P := C)
  let hf := nativeTraceEndClockedMap_mapsTo G hR hsmall e (P := C)
  nativeTraceEndImagePolygonDegrees G φ hR hsmall e hC(C) HC(C)
    (signedSquareClass New(C) none (some i) (f.comp (clockedSquare u))
      (clockedSquare_image_side τ Old id New(C) id f hf u 0 none rfl h₀)
      (clockedSquare_image_side τ Old id New(C) id f hf u 1 (some i) rfl h₁)) -
  nativeTraceEndPolygonDegrees G φ hR hsmall e
    (signedSquareClass Old none (some i) u h₀ h₁)

/-- The second frame change contributes one gauge on all complete physical
chords. The Hamiltonian which produced these chords need not equal C's. -/
theorem exists_heldFinalMap_endpoint_gauge_otherPhysical
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool) :
    ∃ gauge : HamiltonianChord P G.vertexConstraint U(i) → (E → ℤ),
      ∀ (input output : HamiltonianChord P G.vertexConstraint U(i))
        (u : C(Q, Ambient E))
        (h₀ : ∀ r, u (r, 0) ∈ G.vertexConstraint)
        (h₁ : ∀ r, u (r, 1) ∈ U(i)),
        signedSquareEnd u 1 = input.val → signedSquareEnd u 0 = output.val →
        heldFinalMapDegreeDifference G φ hR hsmall e C i u h₀ h₁ = gauge input - gauge output := by
  let : SimplyConnectedSpace (Ambient E) := NativeStageArea.compactStageAmbient_simplyConnected (E := E)
  let τ : Option (Finset E × Bool) → T := nativeTraceEndBoundaryClock
  let f := nativeTraceEndClockedMap (P := C)
  let hf := nativeTraceEndClockedMap_mapsTo G hR hsmall e (P := C)
  let old := nativeTraceEndPolygonDegrees G φ hR hsmall e
  let new := nativeTraceEndImagePolygonDegrees G φ hR hsmall e hC(C) HC(C)
  have hdisc (j : Option (Finset E × Bool))
      (d : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E)) (Old j)).singularHomology Zₘ 2)) :
      new (PolygonClass.disc (X := TopCat.of (Ambient E)) New(C) j
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (B := Old j) (B' := New(C) j)
            (clockedSlice τ f j)
            (clockedSlice_mapsTo τ Old id New(C) id f hf j)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of (Ambient E)) Old j d) := by
    unfold old new
    rw [nativeTraceEndImagePolygonDegrees_disc, nativeTraceEndPolygonDegrees_disc]
    cases j with
    | none =>
      let I := imagePairIso G.vertexConstraint hC(C)
      have he : TopPair.ofSubsetMap (B := Old none) (B' := New(C) none)
          (clockedSlice τ f none) (clockedSlice_mapsTo τ Old id New(C) id f hf none) =
          I.hom := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, CoefficientTransport.imagePairIso_hom_fst]
        apply TopCat.ext
        intro x
        rfl
      rw [he]
      change (imageBrane G.vertexConstraint hC(C) HC(C) (branes G φ none)).evaluate
        (TopPair.singularHomologyMap I.hom Zₘ 2 d) = (branes G φ none).evaluate d
      rw [imageBrane_evaluate]
      apply congrArg (branes G φ none).evaluate
      change (TopPair.singularHomologyMap I.hom Zₘ 2 ≫
        TopPair.singularHomologyMap I.inv Zₘ 2) d = d
      rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
        TopPair.singularHomologyMap_id, ModuleCat.id_apply]
    | some j =>
      have he : TopPair.ofSubsetMap (B := Old (some j)) (B' := New(C) (some j))
          (clockedSlice τ f (some j)) (clockedSlice_mapsTo τ Old id New(C) id f hf (some j)) =
            𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) U(j)) := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
        apply TopCat.ext
        intro x
        erw [TopCat.id_app]
        exact chordFlow_self (I := Iₛ) (M := Ambient E) C 1 x
      rw [he]
      change (nativeTraceEndUpperBrane G φ hR hsmall e j).evaluate
        (TopPair.singularHomologyMap (𝟙 _) Zₘ 2 d) = _
      rw [TopPair.singularHomologyMap_id, ModuleCat.id_apply]
      rfl
  let x₀ : Ambient E := Classical.choice inferInstance
  exact exists_clockedSquare_endpoint_gauge τ Old id New(C) id f hf
    none (some i) rfl rfl x₀ old new hdisc
    (fun x : HamiltonianChord P G.vertexConstraint U(i) ↦ x.val)
    (fun x ↦ x.property.1) (fun x ↦ x.property.2.1)

end JainFirst.Pairwise.GraphCoefficients
