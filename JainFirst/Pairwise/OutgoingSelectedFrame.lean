module

public import JainFirst.Pairwise.OutgoingPhysicalPair
public import JainFirst.Unconditional.CylindricalEndData.Interfaces
public import JainFirst.Pairwise.NativeCylindricalEndWeightedImage
public import JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.OutgoingPhysicalPair
import all JainFirst.Pairwise.UpperHamiltonianAttachment
import all JainFirst.Pairwise.NativeCylindricalEndWeightedImage
import all JainFirst.Pairwise.NativeCylindricalEndCoefficients
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeGraphBackground
import all JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.ClockedSquareCoefficientGauge
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Topology.Category.TopPair

/-!
# The outgoing pair at the held cylindrical parameter

First work on the physical compact targets. To view both boundaries
in the cylindrical final frame, use the same flow of the retained
member on both sides, after the edge isotopy.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 Floer.V4.UpperTransport NativeInterface.V2 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "M₀" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D

open NativeCylindricalOriginalEnds Unconditional.CylindricalEndData JainFirst.Analysis

variable {V : Type} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (s : Finset E)
    (P : StripData (sphereProductForm (Dart E)))

local notation "A" => outgoingIsotopy hR hsmall e P
local notation "i₀" => endIndex e s 0
local notation "U" => nativeTraceEndUpperSupport hR hsmall e i₀
local notation "B" => upperFrameData A P hσ
local notation "OldChord" => HamiltonianChord P G.vertexConstraint (edgeStage (insert e s))
local notation "NewChord" => HamiltonianChord B G.vertexConstraint U

/-- At every time this is the native edge motion followed by the held
cylindrical gauge. In particular it uses the full original chord. -/
theorem outgoing_common_frame_path (C : StripData σ) (t : ChordInterval) (x : M₀) :
    chordFlow C t.val 1 (chordFlow A 0 t.val x) =
      chordFlow C t.val 1 (nativeTraceEdgeEndHomotopy hR hsmall e (t,x)) := by
  rw [outgoingIsotopy_flow]

/-- At the actual selected parameter the shared final frame puts the two
physical supports on the seed lower and the literal outgoing upper brane. -/
theorem outgoing_selected_frame
    {J : SmoothAlmostComplexStructure Iₛ (D → UnitSphere)}
    (hJ : (σ).Compatible J)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ (D → UnitSphere))
    (hupper : ∀ i, (σ).Compatible (upper i))
    {a : D → Vec3} {W : Set (D → UnitSphere)}
    (Q : EndFamily hJ upper hupper a W) (p : HilbertParameters) :
    let C := Q.data p i₀
    let ψ := fun (t : ChordInterval) x ↦ chordFlow C t.val 1 (chordFlow A 0 t.val x)
    (ψ 0 '' G.vertexConstraint, ψ 1 '' edgeStage (insert e s)) =
      (chordFinalLower (originalHeightData hJ upper hupper a i₀) G.vertexConstraint,
        (nativeTraceEndStageBrane hR hsmall e i₀).support) := by
  intro C ψ
  have hC : chordFlow C 0 1 = chordFlow (originalHeightData hJ upper hupper a i₀) 0 1 := by
    funext x
    unfold C chordFlow chordVectorField
    rw [Q.sameHamiltonian p i₀]
  have h₀ : ψ 0 = chordFlow C 0 1 := by
    funext x
    change chordFlow C 0 1 (chordFlow A 0 0 x) = _
    rw [chordFlow_self]
  have h₁ : ψ 1 = chordFlow A 0 1 := by
    funext x
    change chordFlow C 1 1 (chordFlow A 0 1 x) = _
    rw [chordFlow_self]
  rw [h₀, h₁, hC, nativeTraceEndStageBrane_support, ← nativeTraceEndUpperSupport_eq_range]
  have hu := congrArg Prod.snd (outgoing_ordered_pair G hR hsmall e s P)
  exact Prod.ext rfl hu


local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Old" => labels G
local notation "New" => nativeTraceEndLabels G hR hsmall e
local notation "s₀" => insert e s

/-- Use the two installed graph evaluations, on their original families of
labels. The exponent in the graph matrix is the negative of the degree. -/
theorem outgoing_graph_exponents_with_representatives :
    ∃ (r : OldChord ≃ NewChord) (g : OldChord → E → ℤ),
      (∀ x t, (r x).val t = nativeTraceEdgeEndHomotopy hR hsmall e (t,x.val t)) ∧
      ∀ x y, ∃ m : StripModuli x y ≃ₜ StripModuli (r x) (r y),
        (∀ u : {u : Strip P x y // u.Nonstationary},
          ∃ v : {v : Strip B (r x) (r y) // v.Nonstationary},
            m (Quotient.mk (stripTranslation x y) u) =
              Quotient.mk (stripTranslation (r x) (r y)) v ∧
            ∀ z, v.val.map z = nativeTraceEdgeEndHomotopy hR hsmall e (z.2,u.val.map z)) ∧
        ∀ q, -nativeTraceEndModuliEvaluation G φ hR hsmall e B i₀ (m q) -
          stageModuliExponent G φ q = g x - g y := by
  let : SimplyConnectedSpace (D → UnitSphere) :=
    NativeStageArea.compactStageAmbient_simplyConnected (E := E)
  let τ : Bool → ChordInterval := Bool.rec 0 1
  let ρ := stageLabel s₀
  let κ := nativeTraceEndPairLabels i₀
  let f : C(ChordInterval × (D → UnitSphere), (D → UnitSphere)) :=
    ⟨fun p ↦ chordFlow A 0 p.1.val p.2,
      (chordFlow_contMDiff A (hσ).isNondegenerate).continuous.comp
        ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd)⟩
  let J := nativeTraceEdgeEndHomeomorph hR hsmall e
  have ht (x : M₀) : f (1,x) = J x :=
    congrArg (fun i : (D → UnitSphere) ≃ₜ (D → UnitSphere) ↦ i x)
      (outgoingIsotopy_homeomorph hR hsmall e P)
  have hf (j : Bool) (x : M₀) (hx : x ∈ Old (ρ j)) : f (τ j,x) ∈ New (κ j) := by
    cases j
    · change chordFlow A 0 0 x ∈ G.vertexConstraint
      rw [chordFlow_self]
      exact hx
    · exact ⟨x, hx, (ht x).symm⟩
  let old := polygonDegrees G φ
  let new := nativeTraceEndPolygonDegrees G φ hR hsmall e
  have hd (j : Bool)
      (d : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E)) (Old (ρ j))).singularHomology Zₘ 2)) :
      new (PolygonClass.disc (X := TopCat.of (Ambient E)) New (κ j)
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap («B» := Old (ρ j)) (B' := New (κ j)) (clockedSlice τ f j)
            (clockedSlice_mapsTo τ Old ρ New κ f hf j)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of (Ambient E)) Old (ρ j) d) := by
    unfold old new
    rw [nativeTraceEndPolygonDegrees_disc, polygonDegrees, PolygonClass.evaluate_disc]
    cases j
    · have he : TopPair.ofSubsetMap («B» := Old (ρ false)) (B' := New (κ false))
          (clockedSlice τ f false) (clockedSlice_mapsTo τ Old ρ New κ f hf false) =
          𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) G.vertexConstraint) := by
        ext t : 2
        · apply Subtype.ext
          exact chordFlow_self A 0 t.val
        · exact chordFlow_self A 0 t
      rw [he]
      change (branes G φ none).evaluate (TopPair.singularHomologyMap
        (𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) G.vertexConstraint)) Zₘ 2 d) =
        (branes G φ none).evaluate d
      rw [TopPair.singularHomologyMap_id, ModuleCat.id_apply]
    · let j := CoefficientTransport.imagePairIso (edgeStage s₀) J
      have he : TopPair.ofSubsetMap («B» := Old (ρ true)) (B' := New (κ true))
          (clockedSlice τ f true) (clockedSlice_mapsTo τ Old ρ New κ f hf true) = j.hom := by
        ext t : 2
        · apply Subtype.ext
          exact ht t.val
        · exact ht t
      rw [he]
      let β := branes G φ (some s₀)
      change (CoefficientTransport.imageBrane (edgeStage s₀) J
        ⟨nativeTraceEdgeEndHomotopy hR hsmall e⟩ β).evaluate
        (TopPair.singularHomologyMap j.hom Zₘ 2 d) = β.evaluate d
      rw [CoefficientTransport.imageBrane_evaluate]
      apply congrArg β.evaluate
      change (TopPair.singularHomologyMap j.hom Zₘ 2 ≫
        TopPair.singularHomologyMap j.inv Zₘ 2) d = d
      rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
        TopPair.singularHomologyMap_id, ModuleCat.id_apply]
  obtain ⟨g,hg⟩ := exists_clockedSquare_endpoint_gauge τ Old ρ New κ f hf
    false true rfl rfl (Classical.choice inferInstance) old new hd
    (fun x : OldChord ↦ x.val) (fun x ↦ x.property.1) (fun x ↦ x.property.2.1)
  obtain ⟨_,r,_,hr,_,hm,_,_⟩ := outgoing_physical_pair G φ hR hsmall e s P
  refine ⟨r, fun x ↦ -g x, fun x t ↦ (hr x t).trans
    (outgoingIsotopy_flow hR hsmall e P t (x.val t)), fun x y ↦ ?_⟩
  obtain ⟨m,hmk,_⟩ := hm x y
  refine ⟨m, ?_, fun q ↦ ?_⟩
  · intro u
    obtain ⟨v,hv,hh⟩ := hmk u
    exact ⟨v,hv,fun z ↦ (hh z).trans (outgoingIsotopy_flow hR hsmall e P z.2 (u.val.map z))⟩
  induction q using Quotient.inductionOn with
  | h u =>
    obtain ⟨v,hv,hh⟩ := hmk u
    rw [hv]
    have h := hg x y u.val.map u.val.atLower u.val.atUpper
      (ContinuousMap.ext u.val.atInput) (ContinuousMap.ext u.val.atOutput)
    have he : v.val.map = f.comp (clockedSquare u.val.map) := ContinuousMap.ext hh
    change -new (nativeTraceEndPairClassMap G hR hsmall e i₀ v.val.polygonClass) -
      -old (stageClassMap G s₀ u.val.polygonClass) = -g x - -g y
    rw [show ∀ a b : E → ℤ, -a - -b = -(a-b) from fun a b ↦ by abel,
      show ∀ a b : E → ℤ, -a - -b = -(a-b) from fun a b ↦ by abel, neg_inj]
    rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
    unfold nativeTraceEndPairClassMap stageClassMap
    rw [signedSquareClass_map, signedSquareClass_map]
    refine Eq.trans ?_ h
    congr 3

/-- The same gauge on translation classes, forgetting the choice of representative. -/
theorem outgoing_graph_exponents :
    ∃ (r : OldChord ≃ NewChord) (g : OldChord → E → ℤ),
      (∀ x t, (r x).val t = nativeTraceEdgeEndHomotopy hR hsmall e (t,x.val t)) ∧
      ∀ x y, ∃ m : StripModuli x y ≃ₜ StripModuli (r x) (r y),
        ∀ q, -nativeTraceEndModuliEvaluation G φ hR hsmall e B i₀ (m q) -
          stageModuliExponent G φ q = g x - g y := by
  obtain ⟨r,g,hr,hm⟩ := outgoing_graph_exponents_with_representatives G φ hR hsmall e s P
  refine ⟨r,g,hr,fun x y ↦ ?_⟩
  obtain ⟨m,_,he⟩ := hm x y
  exact ⟨m,he⟩

end JainFirst.Pairwise.GraphCoefficients
