module

public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedJets
public import JainFirst.Pairwise.OrdinaryStageBaseTubeGeometry

/-! Product tubular realization in the literal V2 interface. Local charts
are inputs here; the result neither selects the local charts nor identifies
their completed equations with the graph residual. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2
open JainFirst.Unconditional.PSS TrineReindex NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "sC" => baseClosedComplexStrip
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "P₀" => (Fin 0 → ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ

variable (r : V → ℝ) (hr : ∀ v, 0 < r v)
  (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "A" => baseStripNormalizedFibre G φ r hr
local notation "X" => StripW1p δ (baseStripPlanes G φ P) p
local notation "X₀" v:max => StripW1p δ (P v) p
local notation "L" => baseStripNormalizedSource G φ r hr δ P p

/-- Product of local states, represented in the normalized graph domain. -/
def baseStripNormalizedRegion (s : ∀ v, Set (X₀ v)) : Set X :=
  (L) ⁻¹' (Set.pi univ s)

theorem isOpen_baseStripNormalizedRegion (s : ∀ v, Set (X₀ v))
    (h : ∀ v, IsOpen (s v)) : IsOpen (baseStripNormalizedRegion G φ r hr δ P p s) :=
  (isOpen_set_pi Set.finite_univ (fun v _ ↦ h v)).preimage (L).continuous

/-- The selected local smooth cores are relatively dense in the
normalized product of the selected regions. -/
theorem baseStripNormalizedRegion_core (core U : ∀ v, Set (X₀ v))
    (hsub : ∀ v, core v ⊆ U v) (hdense : ∀ v, U v ⊆ closure (core v)) :
    baseStripNormalizedRegion G φ r hr δ P p core ⊆ baseStripNormalizedRegion G φ r hr δ P p U ∧
      baseStripNormalizedRegion G φ r hr δ P p U ⊆
        closure (baseStripNormalizedRegion G φ r hr δ P p core) := by
  constructor
  · intro x hx v hv
    exact hsub v (hx v hv)
  · intro x hx
    unfold baseStripNormalizedRegion
    rw [← (L).preimage_closure, closure_pi_set]
    exact fun v hv ↦ hdense v (hx v hv)

/-- The graph map represented by one state of the normalized graph domain. -/
def baseStripNormalizedMap (f : ∀ v, X₀ v → C(Square,TrineProduct)) (x : X) :
    C(Square,Dart E → UnitSphere) :=
  assembleMapC e (fun v ↦ piMap (f v ((L) x v)))

/-- The selected local tubes and completed values supply a literal graph
tubular realization on the full product of their regions and cores. -/
theorem baseStripNormalized_tubularChartRealization
    (value : ∀ v, X₀ v →L[ℝ] C(sC,Z)) (tube : V → ℂ × Z → TrineProduct)
    (U core : ∀ v, Set (X₀ v)) (f : ∀ v, X₀ v → C(Square,TrineProduct))
    (hval : ∀ v (ξ : ℂ → Z) (x : X₀ v), ContDiffOn ℝ ∞ ξ sC →
      (stripComplexJets x : ℂ → Z × Z × Z) =ᵐ[complexStripMeasure] baseStripComplexRaw δ ξ →
      ∀ z : sC, value v x z = ξ z)
    (hcore : ∀ v (x : X₀ v), x ∈ core v → ∃ ξ : ℂ → Z, ContDiffOn ℝ ∞ ξ sC ∧
      (stripComplexJets x : ℂ → Z × Z × Z) =ᵐ[complexStripMeasure] baseStripComplexRaw δ ξ)
    (hs : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ × Z) I₃ ∞ (tube v) {q | q.1 ∈ sC ∧ ‖q.2‖ < r v})
    (hmap : ∀ v (x : X₀ v), x ∈ U v → ∀ z : sC,
      ‖value v x z‖ < r v ∧ stripMap (f v x) (z.val.re,z.val.im) = tube v (z,value v x z))
    (hinj : ∀ v (z : ℂ), z ∈ sC →
      InjOn (fun a ↦ tube v (z,a)) {a | ‖a‖ < r v}) :
    TubularChartRealization (I := sphereProductModel (Dart E)) sC complexStripMeasure p
      (baseStripComplexRaw δ) (ContinuousLinearMap.id ℝ _) stripComplexJets
      (fun _ ↦ (0 : P₀)) (baseStripNormalizedRegion G φ r hr δ P p U)
      (baseStripNormalizedRegion G φ r hr δ P p core)
      (fun x z ↦ stripMap (baseStripNormalizedMap G φ r hr δ P p f x) (z.re,z.im)) := by
  let val := baseStripNormalizedValue G φ r hr δ P p value
  let T : P₀ × ℂ × W → (Dart E → UnitSphere) :=
    fun q ↦ baseStripTube G φ r tube q.2
  refine ⟨val,T,1,zero_lt_one,?_,?_,?_,?_,?_⟩
  · intro ξ x hξ hx
    exact baseStripNormalizedValue_raw G φ r hr δ P p value hval x ξ hξ hx
  · intro x hx
    choose ξ hξ using fun v ↦ hcore v ((L) x v) (hx v (mem_univ v))
    exact baseStripNormalizedSource_complexRaw_of_locals G φ r hr δ P p x ξ
      (fun v ↦ (hξ v).1) (fun v ↦ (hξ v).2)
  · refine (baseStripTube_contMDiffOn G φ r hr tube sC hs).comp ?_ (fun _ h ↦ h.2)
    exact (ContinuousLinearMap.snd ℝ P₀ (ℂ × W)).contDiff.contDiffOn.contMDiffOn
  · intro x hx z
    let a := fun v ↦ value v ((L) x v) z
    have ha := fun v ↦ hmap v ((L) x v) (hx v (mem_univ v)) z
    change ‖baseTubeDartFibre G φ r a‖ < 1 ∧
      stripMap (assembleMapC e (fun v ↦ piMap (f v ((L) x v)))) (z.val.re,z.val.im) =
        baseStripTube G φ r tube (z, baseTubeDartFibre G φ r a)
    refine ⟨(norm_lt_one_iff_baseTubeLocalFibre G φ r hr _).mpr ?_, ?_⟩
    · rw [baseTubeLocalFibre_dartFibre G φ r hr]
      exact fun v ↦ (ha v).1
    · exact baseStripTube_eq_assembledMap G φ r hr tube _ _ _ a (fun v ↦ (ha v).2)
  · intro _ _ z hz w₁ hw₁ w₂ hw₂ h
    exact baseStripTube_injOn G φ r hr tube z (fun v ↦ hinj v z hz)
      (mem_ball_zero_iff.mp hw₁) (mem_ball_zero_iff.mp hw₂) h

/-- From realized local V2 tubes and one supplied centre in each region,
assemble a realized graph V2 tube, keeping all the local radii. -/
theorem exists_baseStripNormalized_tubularChartRealization
    (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U core : ∀ v, Set (StripW1p δ (P v) p))
    (f : ∀ v, StripW1p δ (P v) p → C(Square,TrineProduct))
    (center : ∀ v, StripW1p δ (P v) p) (hcenter : ∀ v, center v ∈ U v)
    (hlocal : ∀ v, TubularChartRealization (I := I₃) sC complexStripMeasure p
      (baseStripComplexRaw δ) (ContinuousLinearMap.id ℝ _) stripComplexJets
      (fun _ ↦ (0 : P₀)) (U v) (core v)
      (fun x z ↦ stripMap (f v x) (z.re,z.im))) :
    ∃ (ρ : V → ℝ) (hρ : ∀ v, 0 < ρ v),
      TubularChartRealization (I := sphereProductModel (Dart E)) sC complexStripMeasure p
        (baseStripComplexRaw δ) (ContinuousLinearMap.id ℝ _) stripComplexJets
        (fun _ ↦ (0 : P₀)) (baseStripNormalizedRegion G φ ρ hρ δ P p U)
        (baseStripNormalizedRegion G φ ρ hρ δ P p core)
        (fun x z ↦ stripMap (baseStripNormalizedMap G φ ρ hρ δ P p f x) (z.re,z.im)) := by
  choose value tube ρ hρ hv hc hs hm hi using hlocal
  let T : V → ℂ × Z → TrineProduct := fun v q ↦ tube v (0,q)
  refine ⟨ρ,hρ,baseStripNormalized_tubularChartRealization G φ ρ hρ δ P p
    value T U core f hv hc ?_ hm ?_⟩
  · intro v
    have hcomp : ContDiff ℝ ∞ (fun q : ℂ × Z ↦ ((0 : P₀),q)) :=
      contDiff_const.prodMk contDiff_id
    exact (hs v).comp hcomp.contDiffOn.contMDiffOn
      (fun q hq ↦ ⟨⟨center v,hcenter v,rfl⟩,hq.1,hq.2⟩)
  · intro v z hz a ha b hb he
    exact hi v (center v) (hcenter v) z hz
      (mem_ball_zero_iff.mpr ha) (mem_ball_zero_iff.mpr hb) he

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedRegion

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.isOpen_baseStripNormalizedRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.isOpen_baseStripNormalizedRegion

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedRegion_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedRegion_core

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedMap

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalized_tubularChartRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalized_tubularChartRealization

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStripNormalized_tubularChartRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStripNormalized_tubularChartRealization
