module

public import JainFirst.Pairwise.TrineScaledLocalReduction
public import JainFirst.Pairwise.TrineLocalStripTangential

/-! Every actual low-energy strip at sufficiently small scale is the image
of a genuine scalar sine trajectory in one of the two explicit circle charts. -/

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

/-- The vanishing time derivative gives an actual scalar trajectory, and
the entire finite native strip is its image under the explicit circle map. -/
theorem nativeLift_scalar_trajectory
    {D : StripData trineProductForm} (ε : ℝ) (hε : ε^2 ≤ 1)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (other : Bool) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u.map a)
    (hs : ContMDiffOn IP IS ∞ (stripMap v) Floer.closedStrip)
    (hU : ∀ a, ambientMap (v a) ∈ localModelTube)
    (hpair : ∀ a, v a ∈ pairDomain)
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w) :
    ∃ Q : ℝ → ℝ,
      (∀ s, HasDerivAt Q (ε*Real.sin (Q s)) s) ∧
      (∀ z ∈ Floer.closedStrip, stripMap u.map z=circleMap other (axisPoint (Q z.1))) := by
  let Q : ℝ → ℝ := fun s ↦ (liftCoordinates v (s,1/2)).1.1
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hd (z : ℝ × ℝ) (hz : z ∈ openStrip) : DifferentiableAt ℝ (liftCoordinates v) z :=
    (((liftCoordinates_smooth v hs).mono
      (show openStrip ⊆ Floer.closedStrip from fun _ h ↦ Ioo_subset_Icc_self h)).differentiableOn
      (by simp)).differentiableAt (ho.mem_nhds hz)
  have he (z : ℝ × ℝ) (hz : z ∈ openStrip) :=
    nativeLift_sine_equations ε hε hH u other v hv hs hU hpair hJ hz
  have hm : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hQ (s : ℝ) : HasDerivAt Q (ε*Real.sin (Q s)) s := by
    have hline : HasDerivAt (fun r : ℝ ↦ (r,(1/2 : ℝ))) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (1/2 : ℝ))
    have h := (hd (s,1/2) hm).hasFDerivAt.fst.fst.comp_hasDerivAt s
      hline
    change HasDerivAt Q (fderiv ℝ (liftCoordinates v) (s,1/2) (1,0)).1.1 s at h
    rw [(he (s,1/2) hm).2] at h
    exact h
  have htind (s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (liftCoordinates v (s,t)).1.1=Q s := by
    let f : ℝ → ℝ := fun t ↦ (liftCoordinates v (s,t)).1.1
    have hc : Continuous f := by
      have hparam : Continuous (fun t : ℝ ↦ (stripParameter s,chordParameter t)) :=
        continuous_const.prodMk continuous_projIcc
      exact (((continuous_subtype_val.comp v.continuous).fst).fst).comp hparam
    have hf (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt f 0 r := by
      have hline : HasDerivAt (fun t : ℝ ↦ (s,t)) (0,1) r :=
        (hasDerivAt_const r s).prodMk (hasDerivAt_id r)
      have h := (hd (s,r) hr).hasFDerivAt.fst.fst.comp_hasDerivAt r
        hline
      change HasDerivAt f (fderiv ℝ (liftCoordinates v) (s,r) (0,1)).1.1 r at h
      rwa [(he (s,r) hr).1] at h
    have hconst : EqOn f (fun _ ↦ f (1/2)) (Ioo (0 : ℝ) 1) := by
      intro r hr
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun r hr ↦ (hf r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hf r hr).deriv) hr hm
    have hall := hconst.closure hc continuous_const
    rw [closure_Ioo zero_ne_one] at hall
    exact hall ht
  have hp := nativeLift_cotangent_zero ε hε hH u other v hv hs hU hpair hJ
  have hn := nativeLift_normal_zero ε hH u other v hv hs hU hpair hJ
  refine ⟨Q,hQ,?_⟩
  intro z hz
  have hzv : stripMap v z=axisPoint (Q z.1) := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext (htind z.1 z.2 hz) (hp _)) (hn _)
  exact (hv (stripParameter z.1,chordParameter z.2)).symm.trans
    (congrArg (circleMap other) hzv)

/-- Uniform small-scale confinement, the native PDE and the scalar barrier
reduce every actual strip with a linear energy bound to a scalar sine
trajectory on one of the two clean circles. -/
theorem exists_scaledTrine_linearEnergy_scalar_trajectory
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
        u.energy ≤ C*ε → ∃ (other : Bool) (Q : ℝ → ℝ),
          (∀ s, HasDerivAt Q (ε*Real.sin (Q s)) s) ∧
          (∀ z ∈ Floer.closedStrip,
            stripMap u.map z=circleMap other (axisPoint (Q z.1))) := by
  obtain ⟨δ,hδ,hconf⟩ := exists_scaledTrine_linearEnergy_prescribedModel D hK hinter C
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro ε hε x y u hE
  have hεsmall : ε^2 ≤ 1 := by
    have := hε.2.trans_le (min_le_right δ 1)
    nlinarith [hε.1]
  obtain ⟨huK,humodel⟩ := hconf ε ⟨hε.1,hε.2.trans_le (min_le_left δ 1)⟩ x y u hE
  have hJ' (z : ℝ × ℝ) (hz : z ∈ openStrip)
      (w : TangentSpace I₃ (stripMap u.map z)) :
      (D.scaleHamiltonian ε).complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w := by
    rw [StripData.scaleHamiltonian_structure]
    exact hJ z.2 ⟨hz.1.le,hz.2.le⟩ (stripMap u.map z) (huK _) w
  have hH' := scaleHamiltonian_trine_hamiltonian D hH ε
  obtain ⟨other,v,hv,hpair,hU,hs,_⟩ := nativeStrip_exists_reduced_lift_of_model ε hH' u humodel hJ'
  obtain ⟨Q,hQ,hmap⟩ := nativeLift_scalar_trajectory ε hεsmall hH' u other v hv hs hU hpair hJ'
  exact ⟨other,Q,hQ,hmap⟩

end JainFirst.Pairwise.TrineAmbient
