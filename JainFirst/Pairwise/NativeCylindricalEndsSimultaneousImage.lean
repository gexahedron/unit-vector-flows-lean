module

public import JainFirst.Pairwise.MixedStageEndWeights
public import JainFirst.Pairwise.NativeCylindricalTraceSphereEnds
public import JainFirst.Pairwise.HamiltonianImageStripCarriers
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Pairwise.NativeCylindricalTraceSphereEnds
import all JainFirst.Pairwise.SphereEndHamiltonianFlows

/-!
# One Hamiltonian image for the actual cylindrical ends

The actual selected-edge sphere-end map is fixed before a common height
Hamiltonian is chosen. The enlarged family contains every original stage
and its image under that same map; in particular, it contains the torus,
antidiagonal and literal outgoing surgery-sphere ends with unchanged rest
factors. The outgoing support equality includes both polar caps.

The conclusions are actual endpoint nondegeneracy and finite native chord
carriers, with the original prescribed complex structures retained. The
same-Hamiltonian final frame transports the full native strip and isolated
carriers on the literal outgoing support. No independent-data continuation,
new global Lagrangian-embedding certificate, or weighted count comparison
is concluded here.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The selected sphere-end map is the literal smooth Hamiltonian composite,
with the SAME data already chosen for the actual outgoing sphere. -/
theorem contMDiff_nativeTraceSphereEndHomeomorph {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) :
    ContMDiff I₂ I₂ ∞ (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)) := by
  let Q := nativeTraceSphereEndData hR hsmall
  have hRot : ContMDiff I₂ I₂ ∞ (nativeSphereEndRotationFlow Q 1) :=
    (contMDiff_edgeHamiltonianFlow (contMDiff_nativeSphereEndRotationHamiltonian Q)).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hShear : ContMDiff I₂ I₂ ∞
      (nativeSphereEndShearFlow Q.angularParameter Q.scale (-1)) :=
    (contMDiff_edgeHamiltonianFlow
      (contMDiff_nativeSphereEndShearHamiltonian Q.parameter_gt_one Q.scale)).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hMap :
      (nativeSphereEndHomeomorph Q :
        (UnitSphere × UnitSphere) → UnitSphere × UnitSphere) =
      nativeSphereEndShearFlow Q.angularParameter Q.scale (-1) ∘
        nativeSphereEndRotationFlow Q 1 := by
    funext x
    exact nativeSphereEndHomeomorph_apply Q x
  change ContMDiff I₂ I₂ ∞ (nativeSphereEndHomeomorph Q)
  rw [hMap]
  exact hShear.comp hRot

/-- Act only on the two original darts of the selected edge. Every remaining
sphere coordinate is literally unchanged; no regrouping choice is made. -/
def nativeTraceEdgeEndMap {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (e : E) (x : D → UnitSphere) (d : D) : UnitSphere :=
  if d.1 = e then
    if d.2 then
      (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)
        (x (e,false),x (e,true))).2
    else
      (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)
        (x (e,false),x (e,true))).1
  else x d

omit [Fintype E] in
@[simp] theorem nativeTraceEdgeEndMap_at_edge {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (x : D → UnitSphere) :
    (nativeTraceEdgeEndMap hR hsmall e x (e,false),
      nativeTraceEdgeEndMap hR hsmall e x (e,true)) =
      nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)
        (x (e,false),x (e,true)) := by
  simp only [nativeTraceEdgeEndMap, Bool.false_eq_true, ite_false, ite_true]

omit [Fintype E] in
@[simp] theorem nativeTraceEdgeEndMap_away {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (x : D → UnitSphere)
    (d : D) (hd : d.1 ≠ e) : nativeTraceEdgeEndMap hR hsmall e x d = x d := by
  simp only [nativeTraceEdgeEndMap, ite_eq_right hd]

theorem contMDiff_nativeTraceEdgeEndMap {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    ContMDiff Iₛ Iₛ ∞ (nativeTraceEdgeEndMap hR hsmall e) := by
  apply contMDiff_pi_iff.2
  intro d
  by_cases hd : d.1 = e
  · have hPair : ContMDiff Iₛ I₂ ∞
        (fun x : D → UnitSphere ↦ (x (e,false),x (e,true))) :=
      contMDiff_apply.prodMk contMDiff_apply
    have hEnd : ContMDiff Iₛ I₂ ∞
        (fun x : D → UnitSphere ↦
          nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)
            (x (e,false),x (e,true))) := by
      simpa only [Function.comp_def] using
        (contMDiff_nativeTraceSphereEndHomeomorph hR hsmall).comp hPair
    cases hb : d.2
    · simpa only [nativeTraceEdgeEndMap, ite_eq_left hd, hb,
        Bool.false_eq_true, ite_false] using hEnd.fst
    · simpa only [nativeTraceEdgeEndMap, ite_eq_left hd, hb, ite_true] using hEnd.snd
  · simpa only [nativeTraceEdgeEndMap, ite_eq_right hd] using
      (contMDiff_apply : ContMDiff Iₛ (𝓡 2) ∞ (fun x : D → UnitSphere ↦ x d))

/-- The literal outgoing sphere support in the original dart coordinates,
with the remaining stage factors kept exactly as before. -/
def nativeTraceOutgoingStage (R : ℝ) (stage : Finset E) (e : E) :
    Set (D → UnitSphere) :=
  {x | (x (e,false),x (e,true)) ∈ nativeSmoothedSurgerySphere R ∧
    ∀ f, f ≠ e →
      if f ∈ stage then (x (f,true) : Vec3) = -(x (f,false) : Vec3)
      else ∀ b : Bool, (x (f,b) : Vec3) 2 = 0}

omit [Fintype E] in
/-- The SAME actual sphere-end Hamiltonian map has exactly the literal full
outgoing support, including the poles, and leaves every other edge factor.
The range identity itself needs no hypothesis e∉stage; that hypothesis is
only needed when naming the other stage as a torus end. -/
theorem nativeTraceEdgeEndMap_image_edgeStage_insert {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (stage : Finset E) :
    nativeTraceEdgeEndMap hR hsmall e '' edgeStage (insert e stage) =
      nativeTraceOutgoingStage R stage e := by
  let Q := nativeTraceSphereEndData hR hsmall
  have hImage : nativeSphereEndHomeomorph Q '' {p : UnitSphere × UnitSphere | p.1 = -p.2} =
      nativeSmoothedSurgerySphere R := nativeTraceSphereEndData_image hR hsmall
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    constructor
    · rw [nativeTraceEdgeEndMap_at_edge]
      rw [← hImage]
      have h := hy e
      rw [ite_eq_left (Finset.mem_insert_self e stage)] at h
      have hyPair : y (e,true) = -y (e,false) :=
        Subtype.ext (h.trans (coe_neg_sphere _).symm)
      refine ⟨(y (e,false),y (e,true)),?_,rfl⟩
      change y (e,false) = -y (e,true)
      rw [hyPair,neg_neg]
    · intro f hf
      have h := hy f
      simpa [nativeTraceEdgeEndMap, Finset.mem_insert, hf] using h
  · rintro ⟨hx,hRest⟩
    rw [← hImage] at hx
    obtain ⟨q,hq,hqx⟩ := hx
    have hq' : q.2 = -q.1 := by rw [hq,neg_neg]
    let y : D → UnitSphere := fun d ↦
      if d.1 = e then if d.2 then q.2 else q.1 else x d
    have hy : y ∈ edgeStage (insert e stage) := by
      intro f
      by_cases hf : f = e
      · subst f
        rw [ite_eq_left (Finset.mem_insert_self e stage)]
        have h := congrArg (fun z : UnitSphere ↦ (z : Vec3)) hq'
        simpa [y,coe_neg_sphere] using h
      · simpa [y,Finset.mem_insert,hf] using hRest f hf
    refine ⟨y,hy,?_⟩
    funext d
    rcases d with ⟨f,b⟩
    by_cases hf : f = e
    · subst f
      cases b
      · simpa [nativeTraceEdgeEndMap,y,Q] using congrArg Prod.fst hqx
      · simpa [nativeTraceEdgeEndMap,y,Q] using congrArg Prod.snd hqx
    · simp [nativeTraceEdgeEndMap,y,hf]

/-- False gives an ordinary stage. True gives its image under the fixed
actual outgoing-sphere map on the selected edge. Both use the SAME compact
source manifold and dimension for each stage. -/
def nativeTraceEndStageParam {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (e : E) (i : Finset E × Bool) : NativeStageCarrier i.1 → D → UnitSphere :=
  match i.2 with
  | false => nativeStageParam i.1
  | true => nativeTraceEdgeEndMap hR hsmall e ∘ nativeStageParam i.1

theorem contMDiff_nativeTraceEndStageParam {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (i : Finset E × Bool) :
    ContMDiff (nativeStageModel i.1) Iₛ ∞ (nativeTraceEndStageParam hR hsmall e i) := by
  rcases i with ⟨s,b⟩
  cases b
  · exact contMDiff_nativeStageParam s
  · exact (contMDiff_nativeTraceEdgeEndMap hR hsmall e).comp (contMDiff_nativeStageParam s)

omit [Fintype E] in
/-- This actual family member parametrizes the entire literal outgoing
sphere times unchanged rest; no supplied support equality is required. -/
theorem range_nativeTraceEndStageParam_outgoing {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (stage : Finset E) :
    range (nativeTraceEndStageParam hR hsmall e (insert e stage,true)) =
      nativeTraceOutgoingStage R stage e := by
  change range (nativeTraceEdgeEndMap hR hsmall e ∘ nativeStageParam (insert e stage)) = _
  rw [Set.range_comp,range_nativeStageParam,
    nativeTraceEdgeEndMap_image_edgeStage_insert hR hsmall e stage]

/-- One actual height parameter serves ALL original stages together with
their fixed actual selected-edge images. The chosen reference J is retained.
No nondegeneracy, finite-chord or desired transversality certificate is input. -/
theorem exists_nativeTraceEnds_simultaneous_finite_chords {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (reference : StripData σ) :
    ∃ a : D → Vec3,
      (sphereHeightStripData reference a).complexStructure = reference.complexStructure ∧
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints
          (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
          (I₁ := nativeStageModel i.1)
          (sphereHeightStripData reference a) (vertexBraneParam G φ)
          (nativeTraceEndStageParam hR hsmall e i)) ∧
      ∀ i : Finset E × Bool, Finite (HamiltonianChord (sphereHeightStripData reference a)
        G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall e i))) := by
  have hdim (i : Finset E × Bool) :
      Module.finrank ℝ (V → Fin 3 → ℝ) +
        Module.finrank ℝ ((i.1 → EuclideanSpace ℝ (Fin 2)) ×
          (StageEquatorDart i.1 → EuclideanSpace ℝ (Fin 1))) =
            Module.finrank ℝ (D → EuclideanSpace ℝ (Fin 2)) :=
    mixedStage_complementary_dimensions G φ i.1
  obtain ⟨a,hEnd,hFinite⟩ :=
    exists_sphereHeight_simultaneous_finite_chords (ι := Finset E × Bool)
      (IA := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (fun i ↦ nativeStageModel i.1) reference (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR hsmall e)
      (contMDiff_vertexBraneParam G φ)
      (contMDiff_nativeTraceEndStageParam hR hsmall e) hdim
  refine ⟨a,rfl,hEnd,fun i ↦ ?_⟩
  rw [← range_vertexBraneParam G φ]
  exact hFinite i

omit [DecidableEq E] in
/-- The selected height flow is independent of the reference complex structure.
This preserves separately prescribed J-families rather than replacing them
by one common reference structure. -/
theorem nativeTraceEnds_heightFlow_reference_eq (reference₀ reference₁ : StripData σ)
    (a : D → Vec3) (s t : ℝ) (x : D → UnitSphere) :
    chordFlow (sphereHeightStripData reference₀ a) s t x =
      chordFlow (sphereHeightStripData reference₁ a) s t x := by
  have hH : (sphereHeightStripData reference₀ a).hamiltonian =
      (sphereHeightStripData reference₁ a).hamiltonian := rfl
  unfold chordFlow chordVectorField
  rw [hH]

/-- One common height Hamiltonian works with an ENTIRE fixed family of
separately prescribed end complex structures. Each original J is retained;
the actual chord paths and time maps coincide across the reference choices. -/
theorem exists_nativeTraceEnds_simultaneous_finite_chords_prescribedReferences {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    (reference : Finset E × Bool → StripData σ) :
    ∃ a : D → Vec3,
      (∀ i, (sphereHeightStripData (reference i) a).complexStructure =
        (reference i).complexStructure) ∧
      (∀ i j s t x, chordFlow (sphereHeightStripData (reference i) a) s t x =
        chordFlow (sphereHeightStripData (reference j) a) s t x) ∧
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints
          (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
          (I₁ := nativeStageModel i.1)
          (sphereHeightStripData (reference i) a) (vertexBraneParam G φ)
          (nativeTraceEndStageParam hR hsmall e i)) ∧
      ∀ i : Finset E × Bool, Finite (HamiltonianChord (sphereHeightStripData (reference i) a)
        G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall e i))) := by
  obtain ⟨a, _, hEnd, hFinite⟩ :=
    exists_nativeTraceEnds_simultaneous_finite_chords G φ hR hsmall e (reference (∅,false))
  refine ⟨a, fun _ ↦ rfl,
    fun i j s t x ↦ nativeTraceEnds_heightFlow_reference_eq (reference i) (reference j) a s t x,
    ?_, ?_⟩
  · intro i
    let P₀ := sphereHeightStripData (reference (∅,false)) a
    let Pᵢ := sphereHeightStripData (reference i) a
    have hFlow : chordFlow P₀ = chordFlow Pᵢ := by
      funext s t x
      exact nativeTraceEnds_heightFlow_reference_eq
        (reference (∅,false)) (reference i) a s t x
    have hPairs : chordEndpointPairs P₀ (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR hsmall e i) =
        chordEndpointPairs Pᵢ (vertexBraneParam G φ)
          (nativeTraceEndStageParam hR hsmall e i) := by
      ext p
      change (chordFlow P₀ 0 1 (vertexBraneParam G φ p.1) =
          nativeTraceEndStageParam hR hsmall e i p.2) ↔
        (chordFlow Pᵢ 0 1 (vertexBraneParam G φ p.1) =
          nativeTraceEndStageParam hR hsmall e i p.2)
      rw [hFlow]
    have hDifference : chordEndpointDifference P₀ (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR hsmall e i) =
        chordEndpointDifference Pᵢ (vertexBraneParam G φ)
          (nativeTraceEndStageParam hR hsmall e i) := by
      funext p q
      unfold chordEndpointDifference
      rw [hFlow]
    have hNative := hEnd i
    change NondegenerateChordEndpoints
      (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel i.1) P₀ (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR hsmall e i) at hNative
    unfold NondegenerateChordEndpoints at hNative ⊢
    rw [← hPairs, ← hDifference]
    exact hNative
  · intro i
    exact hFinite i

/-- The useful concrete finite-generator output names the literal outgoing
support. The stronger family simultaneously retains every ordinary stage.
The endpoint certificate is on the actual smooth parametrizations; this is
not a newly exported NondegeneratePair/Lagrangian-embedding package. -/
theorem exists_nativeTraceOutgoing_simultaneous_finite_chords {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (stage : Finset E)
    (reference : StripData σ) :
    ∃ a : D → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints
          (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
          (I₁ := nativeStageModel i.1)
          (sphereHeightStripData reference a) (vertexBraneParam G φ)
          (nativeTraceEndStageParam hR hsmall e i)) ∧
      (∀ t : Finset E, Finite (HamiltonianChord (sphereHeightStripData reference a)
        G.vertexConstraint (edgeStage t))) ∧
      Finite (HamiltonianChord (sphereHeightStripData reference a)
        G.vertexConstraint (nativeTraceOutgoingStage R stage e)) := by
  obtain ⟨a,_,hEnd,hFinite⟩ :=
    exists_nativeTraceEnds_simultaneous_finite_chords G φ hR hsmall e reference
  refine ⟨a,hEnd,?_,?_⟩
  · intro t
    have h := hFinite (t,false)
    simpa only [nativeTraceEndStageParam,range_nativeStageParam] using h
  · have h := hFinite (insert e stage,true)
    rw [range_nativeTraceEndStageParam_outgoing hR hsmall e stage] at h
    exact h

/-- The actual outgoing-support solution carrier in the SAME selected
Hamiltonian is transported with its full original chord paths. -/
def nativeTraceOutgoingFinalFrameStripHomeomorph (R : ℝ) (e : E) (stage : Finset E)
    (P : StripData σ)
    (input output : HamiltonianChord P G.vertexConstraint (nativeTraceOutgoingStage R stage e)) :
    Strip P input output ≃ₜ
      Strip (chordFinalFrameData P (sphereProductForm_isSymplectic D))
        (chordFinalFrameChord P (sphereProductForm_isSymplectic D) input)
        (chordFinalFrameChord P (sphereProductForm_isSymplectic D) output) :=
  chordFinalFrameStripHomeomorph (sphereProductForm_isSymplectic D)

/-- The literal complete outgoing-support isolated carrier is transported;
no index filter or whole-fibre finiteness is inserted. -/
def nativeTraceOutgoingFinalFrameIsolatedHomeomorph (R : ℝ) (e : E) (stage : Finset E)
    (P : StripData σ)
    (input output : HamiltonianChord P G.vertexConstraint (nativeTraceOutgoingStage R stage e)) :
    SplitProduct.IsolatedStrip input output ≃ₜ
      SplitProduct.IsolatedStrip
        (chordFinalFrameChord P (sphereProductForm_isSymplectic D) input)
        (chordFinalFrameChord P (sphereProductForm_isSymplectic D) output) :=
  chordFinalFrameIsolatedHomeomorph (sphereProductForm_isSymplectic D)

/- The three physical ends for e ∉ s are the following members of this family:
     (s,false)              : the actual torus × unchanged rest;
     (insert e s,false)     : the actual antidiagonal × unchanged rest;
     (insert e s,true)      : the literal deformed sphere × unchanged rest.
The last identification uses nativeTraceSphereEndData_image and
nativeTraceEdgeEndMap_at_edge/away, not a new outgoing-sphere choice.
The range equality is exported above as range_nativeTraceEndStageParam_outgoing.

After choosing a ONCE, apply chordFinalFrameData to this SAME P for every i.
chordFinalFrameChord_apply retains the entire original chord path through
its exact endpoint-flow formula; chordPhysicalFrameStrip is its true inverse.
Those existing constructions do not identify independent graph-stage data.
-/

end JainFirst.Pairwise
