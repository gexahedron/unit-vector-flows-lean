module

public import JainFirst.Pairwise.TrineLocalChordTangential
public import JainFirst.Pairwise.TrineScaledConfinement
public import JainFirst.Floer.HamiltonianStationaryStripCore

/-! Every actual chord at sufficiently small positive Hamiltonian scale is
one of the four explicit constant chords. The global confinement statement
is obtained by applying strip confinement to its zero-energy stationary strip. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- The circle chart depends on the angle only through its sine and cosine. -/
theorem circleMap_axis_eq_of_sin_cos (other : Bool) {q r : ℝ}
    (hs : Real.sin q=Real.sin r) (hc : Real.cos q=Real.cos r) :
    circleMap other (axisPoint q)=circleMap other (axisPoint r) := by
  have hv :
      (SphereCylinder.angleVector (q,0),
        (SphereCylinder.angleVector (q+2*Real.pi/3,0),
         SphereCylinder.angleVector (q-2*Real.pi/3,0))) =
      (SphereCylinder.angleVector (r,0),
        (SphereCylinder.angleVector (r+2*Real.pi/3,0),
         SphereCylinder.angleVector (r-2*Real.pi/3,0))) := by
    simp only [SphereCylinder.angleVector,Real.sin_add,Real.cos_add,
      Real.sin_sub,Real.cos_sub,hs,hc]
  have he := (ambientMap_axisPoint_coe q).trans (hv.trans (ambientMap_axisPoint_coe r).symm)
  have ha : ambientMap (axisPoint q)=ambientMap (axisPoint r) :=
    Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Prod.ext (Subtype.ext (congrArg (fun w : Vec3 × (Vec3 × Vec3) ↦ w.2.1) he))
        (Subtype.ext (congrArg (fun w : Vec3 × (Vec3 × Vec3) ↦ w.2.2) he)))
  cases other
  · exact ha
  · exact congrArg swapLast ha

/-- The two critical angles on either circle give exactly the named endpoints. -/
theorem circleMap_critical_eq_arcEndPoint (other : Bool) {q : ℝ} (hq : Real.sin q=0) :
    ∃ input : Bool, circleMap other (axisPoint q)=globalArcEndPoint other input := by
  have hc : Real.cos q ^ 2=1 := by
    have h := Real.sin_sq_add_cos_sq q
    rw [hq,zero_pow (by decide : 2≠0),zero_add] at h
    exact h
  rcases sq_eq_one_iff.mp hc with hp|hm
  · refine ⟨false,circleMap_axis_eq_of_sin_cos other ?_ ?_⟩
    · simpa [endAngle] using hq
    · simpa [endAngle] using hp
  · refine ⟨true,circleMap_axis_eq_of_sin_cos other ?_ ?_⟩
    · simpa [endAngle,arcEnd] using hq
    · simpa [endAngle,arcEnd] using hm

/-- Exact model containment classifies the entire actual native chord. -/
theorem nativeChord_eq_arcEndPoint_of_model
    {D : StripData trineProductForm} (ε : ℝ) (hε : ε^2 ≤ 1) (hεne : ε≠0)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (x : HamiltonianChord D globalTrine globalEquators)
    (hmodel : (∀ t, x.val t ∈ localModelTube) ∨
      (∀ t, x.val t ∈ swapLast '' (localModelTube : Set TrineProduct))) :
    ∃ other input : Bool, ∀ t, x.val t=globalArcEndPoint other input := by
  let u := chordStationaryStrip D x
  obtain ⟨other,hother⟩ : ∃ other : Bool,
      ∀ a : Square, u.map a ∈ modelSwap other '' (localModelTube : Set TrineProduct) := by
    rcases hmodel with hp|hn
    · exact ⟨false,fun a ↦ ⟨x.val a.2,hp a.2,rfl⟩⟩
    · exact ⟨true,fun a ↦ hn a.2⟩
  obtain ⟨v,hv,hpair,_hs⟩ := exists_circleModel_lift other u.map u.smooth hother
  let v₀ : C(ChordInterval,ambientDomain) :=
    ⟨fun t ↦ v (chordStart,t),v.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hv₀ (t) : circleMap other (v₀ t)=x.val t := hv (chordStart,t)
  have hU (t) : ambientMap (v₀ t) ∈ localModelTube := by
    obtain ⟨p,hp,he⟩ := hother (chordStart,t)
    have hh : ambientMap (v₀ t)=p := by
      apply (modelSwap other).injective
      change modelSwap other (ambientMap (v₀ t))=modelSwap other p
      rw [modelSwap_ambientMap]
      exact (hv₀ t).trans he.symm
    rwa [hh]
  obtain ⟨q,hq,hval⟩ := nativeChord_lift_constant_critical ε hε hεne hH x other v₀ hv₀ hU
    (fun t ↦ hpair (chordStart,t))
  obtain ⟨input,hinput⟩ := circleMap_critical_eq_arcEndPoint other hq
  refine ⟨other,input,fun t ↦ ?_⟩
  have ht : v₀ t=axisPoint q := Subtype.ext (hval t)
  exact (hv₀ t).symm.trans ((congrArg (circleMap other) ht).trans hinput)

/-- A zero-energy stationary strip supplies global confinement for every
native chord, so no additional small-Hamiltonian-flow theorem is needed. -/
theorem exists_scaledTrine_fourChord_classification
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ x : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators,
        ∃ other input : Bool, ∀ t, x.val t=globalArcEndPoint other input := by
  obtain ⟨δ,hδ,hconf⟩ := exists_scaledTrine_prescribedModel_radius D isClosed_univ
    (by simpa only [interior_univ] using subset_univ (globalTrine ∩ globalEquators))
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro ε hε x
  let u := chordStationaryStrip (D.scaleHamiltonian ε) x
  have hscale : |ε|<δ := by
    rw [abs_of_pos hε.1]
    exact hε.2.trans_le (min_le_left _ _)
  have henergy : u.energy<δ := by rw [chordStationaryStrip_energy]; exact hδ
  have hmodel := (hconf ε hscale x x u henergy).2
  apply nativeChord_eq_arcEndPoint_of_model ε
    (by have := hε.2.trans_le (min_le_right δ 1); nlinarith [hε.1]) hε.1.ne'
    (scaleHamiltonian_trine_hamiltonian D hH ε) x
  exact hmodel.imp (fun h t ↦ h (chordStart,t)) (fun h t ↦ h (chordStart,t))

end JainFirst.Pairwise.TrineAmbient
