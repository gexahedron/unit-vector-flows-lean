module

public import JainFirst.Pairwise.TrineLocalStripNormal
public import JainFirst.Pairwise.TrineScaledConfinement

/-! End-to-end local reduction for actual low-energy strips. The small-scale
confinement theorem supplies the compactified model; native coordinate
transport and the holomorphic-square argument then remove the four normal
coordinates. The result retains only the two tangential equations. -/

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

/-- Compactified containment in either model gives a genuine reduced lift
of every native solution, including both boundary conditions and equations. -/
theorem nativeStrip_exists_reduced_lift_of_model
    {D : StripData trineProductForm} (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (hmodel : (∀ a, u.map a ∈ localModelTube) ∨
      (∀ a, u.map a ∈ swapLast '' (localModelTube : Set TrineProduct)))
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w) :
    ∃ (other : Bool) (v : C(Square,ambientDomain)),
      (∀ a, circleMap other (v a)=u.map a) ∧
      (∀ a, v a ∈ pairDomain) ∧
      (∀ a, ambientMap (v a) ∈ localModelTube) ∧
      ContMDiffOn IP IS ∞ (stripMap v) closedStrip ∧
      (∀ a, (v a).val.2=((0,0),(0,0))) ∧
      (∀ s : ChordInterval,
        (v (s,chordStart)).val.1.2=0 ∧ (v (s,chordFinish)).val.1.2=0) ∧
      (∀ z ∈ openStrip,
        (fderiv ℝ (liftCoordinates v) z (1,0)).1.1 -
          (fderiv ℝ (liftCoordinates v) z (0,1)).1.2 =
            ε*Real.sin (liftCoordinates v z).1.1*Real.cos (liftCoordinates v z).1.2 ∧
        (fderiv ℝ (liftCoordinates v) z (1,0)).1.2 +
          (fderiv ℝ (liftCoordinates v) z (0,1)).1.1 =
            ε*Real.cos (liftCoordinates v z).1.1*Real.sin (liftCoordinates v z).1.2) := by
  obtain ⟨other,hother⟩ : ∃ other : Bool,
      ∀ a, u.map a ∈ modelSwap other '' (localModelTube : Set TrineProduct) := by
    rcases hmodel with hpos|hneg
    · exact ⟨false,fun a ↦ ⟨u.map a,hpos a,rfl⟩⟩
    · exact ⟨true,hneg⟩
  obtain ⟨v,hv,hpair,hs⟩ := exists_circleModel_lift other u.map u.smooth hother
  have hU (a : Square) : ambientMap (v a) ∈ localModelTube := by
    obtain ⟨p,hp,he⟩ := hother a
    have hh : ambientMap (v a)=p := by
      apply (modelSwap other).injective
      change modelSwap other (ambientMap (v a))=modelSwap other p
      rw [modelSwap_ambientMap]
      exact (hv a).trans he.symm
    rwa [hh]
  refine ⟨other,v,hv,hpair,hU,hs,
    nativeLift_normal_zero ε hH u other v hv hs hU hpair hJ,?_,?_⟩
  · intro s
    exact ⟨((circleMap_trine_iff other _ (hpair _)).mp
      (by rw [hv]; exact u.atLower s)).1,
      ((circleMap_equators_iff other _).mp (by rw [hv]; exact u.atUpper s)).1⟩
  · intro z hz
    have he := (balanced_residual_iff ε (liftCoordinates v z) _ _).mp
      (nativeLift_balanced_equation ε hH u other v hv hs hU hJ hz)
    exact ⟨he.1,he.2.1⟩

/-- Every sufficiently small positive scale and every strip satisfying a
linear energy bound admits an actual compactified lift with all four normal
coordinates zero. The prescribed structure may depend on time and only has
to agree with the local model on the fixed closed region K. -/
theorem exists_scaledTrine_linearEnergy_reduced_lift
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators)
        (u : Strip (D.scaleHamiltonian ε) x y),
        u.energy ≤ C*ε → ∃ (other : Bool) (v : C(Square,ambientDomain)),
          (∀ a, circleMap other (v a)=u.map a) ∧
          (∀ a, v a ∈ pairDomain) ∧
          (∀ a, ambientMap (v a) ∈ localModelTube) ∧
          ContMDiffOn IP IS ∞ (stripMap v) closedStrip ∧
          (∀ a, (v a).val.2=((0,0),(0,0))) ∧
          (∀ s : ChordInterval,
            (v (s,chordStart)).val.1.2=0 ∧ (v (s,chordFinish)).val.1.2=0) ∧
          (∀ z ∈ openStrip,
            (fderiv ℝ (liftCoordinates v) z (1,0)).1.1 -
              (fderiv ℝ (liftCoordinates v) z (0,1)).1.2 =
                ε*Real.sin (liftCoordinates v z).1.1*Real.cos (liftCoordinates v z).1.2 ∧
            (fderiv ℝ (liftCoordinates v) z (1,0)).1.2 +
              (fderiv ℝ (liftCoordinates v) z (0,1)).1.1 =
                ε*Real.cos (liftCoordinates v z).1.1*Real.sin (liftCoordinates v z).1.2) := by
  obtain ⟨ε₀,hε₀,hconf⟩ := exists_scaledTrine_linearEnergy_prescribedModel D hK hinter C
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε x y u hE
  obtain ⟨huK,humodel⟩ := hconf ε hε x y u hE
  apply nativeStrip_exists_reduced_lift_of_model ε
    (scaleHamiltonian_trine_hamiltonian D hH ε) u humodel
  intro z hz w
  rw [StripData.scaleHamiltonian_structure]
  exact hJ z.2 ⟨hz.1.le,hz.2.le⟩ (stripMap u.map z) (huK _) w

end JainFirst.Pairwise.TrineAmbient
