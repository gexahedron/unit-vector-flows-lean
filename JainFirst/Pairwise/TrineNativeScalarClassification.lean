module

public import JainFirst.Pairwise.BalancedScalarClassification
public import JainFirst.Pairwise.TrineScaledScalarReduction
public import JainFirst.Pairwise.TrineSmallChords
public import JainFirst.Pairwise.TrineGlobalModuli

/-! Every nonstationary native strip contained in the prescribed local model is
a translate of one of the explicit semicircle strips. This classification is
independent of an energy bound; energy enters only through confinement. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- The finite part of each native compactified arc has its stated circle parameter. -/
theorem globalArcMap_finite (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (s : ℝ) (t : ChordInterval) :
    globalArcMap other negative ε hε (stripParameter s,t)=
      circleMap other (axisPoint (arcAngle negative ε s)) := by
  change circleMap other (axisPoint (flatArc negative ε hε (stripParameter s,t)).1)=_
  rw [flatArc_finite]

/-- Model containment alone gives the scalar equation for an actual native strip. -/
theorem nativeStrip_exists_scalar_trajectory_of_model
    {D : StripData trineProductForm} (ε : ℝ) (hε : ε^2 ≤ 1)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (hmodel : (∀ a, u.map a ∈ localModelTube) ∨
      (∀ a, u.map a ∈ swapLast '' (localModelTube : Set TrineProduct)))
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w) :
    ∃ (other : Bool) (Q : ℝ → ℝ),
      (∀ s, HasDerivAt Q (ε*Real.sin (Q s)) s) ∧
      (∀ z ∈ Floer.closedStrip, stripMap u.map z=circleMap other (axisPoint (Q z.1))) := by
  obtain ⟨other,v,hv,hpair,hU,hs,_hnormal,_hboundary,_hequation⟩ :=
    nativeStrip_exists_reduced_lift_of_model ε hH u hmodel hJ
  obtain ⟨Q,hQ,hcoord⟩ := nativeLift_scalar_trajectory ε hε hH u other v hv hs hU hpair hJ
  exact ⟨other,Q,hQ,hcoord⟩

/-- A nonstationary strip with an actual scalar trajectory is one of the two
native arcs, up to translation in the strip coordinate. -/
theorem nativeStrip_exists_arc_translate_of_scalar
    {D : StripData trineProductForm} (ε : ℝ) (hε : 0<ε)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (hu : u.Nonstationary) (other : Bool) (Q : ℝ → ℝ)
    (hQ : ∀ s, HasDerivAt Q (ε*Real.sin (Q s)) s)
    (hcoord : ∀ z ∈ Floer.closedStrip,
      stripMap u.map z=circleMap other (axisPoint (Q z.1))) :
    ∃ (negative : Bool) (a : ℝ), ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s,t)=
        globalArcMap other negative ε hε (stripParameter (s+a),t) := by
  have hfinite (s : ℝ) (t : ChordInterval) :
      u.map (stripParameter s,t)=circleMap other (axisPoint (Q s)) := by
    simpa only [stripMap,chordParameter,projIcc_val] using
      hcoord (s,(t : ℝ)) t.property
  have h₀ : Real.sin (Q 0)≠0 := by
    intro hzero
    have hphase := scalarSine_phase_constant ε hQ hzero
    obtain ⟨s,r,t,hn⟩ := hu
    apply hn
    rw [hfinite,hfinite]
    exact circleMap_axis_eq_of_sin_cos other
      ((hphase s).1.trans (hphase r).1.symm)
      ((hphase s).2.trans (hphase r).2.symm)
  rcases scalarSine_phase_classification ε hε hQ h₀ with ⟨a,ha⟩|⟨a,ha⟩
  · refine ⟨false,a,fun s t ↦ ?_⟩
    rw [hfinite,globalArcMap_finite]
    exact circleMap_axis_eq_of_sin_cos other (ha s).1 (ha s).2
  · refine ⟨true,a,fun s t ↦ ?_⟩
    rw [hfinite,globalArcMap_finite]
    exact circleMap_axis_eq_of_sin_cos other (ha s).1 (ha s).2

/-- Every model-contained nonstationary native strip is a translate of one of
the four displayed arcs. No energy bound is assumed in this local assertion. -/
theorem nativeStrip_exists_arc_translate_of_model
    {D : StripData trineProductForm} (ε : ℝ) (hε : 0<ε) (hεsmall : ε^2 ≤ 1)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (hu : u.Nonstationary)
    (hmodel : (∀ a, u.map a ∈ localModelTube) ∨
      (∀ a, u.map a ∈ swapLast '' (localModelTube : Set TrineProduct)))
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w) :
    ∃ (other negative : Bool) (a : ℝ), ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s,t)=
        globalArcMap other negative ε hε (stripParameter (s+a),t) := by
  obtain ⟨other,Q,hQ,hcoord⟩ :=
    nativeStrip_exists_scalar_trajectory_of_model ε hεsmall hH u hmodel hJ
  obtain ⟨negative,a,ha⟩ :=
    nativeStrip_exists_arc_translate_of_scalar ε hε u hu other Q hQ hcoord
  exact ⟨other,negative,a,ha⟩

/-- The actual native small-energy moduli are exhausted by the displayed arcs:
confinement supplies the model, and the scalar equation supplies the translation. -/
theorem exists_scaledTrine_linearEnergy_arc_classification
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀),
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators)
        (u : Strip (D.scaleHamiltonian ε) x y),
        u.Nonstationary → u.energy ≤ C*ε →
        ∃ (other negative : Bool) (a : ℝ), ∀ (s : ℝ) (t : ChordInterval),
          u.map (stripParameter s,t)=
            globalArcMap other negative ε hε.1 (stripParameter (s+a),t) := by
  obtain ⟨ε₀,hε₀,hscalar⟩ :=
    exists_scaledTrine_linearEnergy_scalar_trajectory D hH hK hinter hJ C
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε x y u hu hE
  obtain ⟨other,Q,hQ,hcoord⟩ := hscalar ε hε x y u hE
  obtain ⟨negative,a,ha⟩ :=
    nativeStrip_exists_arc_translate_of_scalar ε hε.1 u hu other Q hQ hcoord
  exact ⟨other,negative,a,ha⟩

end JainFirst.Pairwise.TrineAmbient
