module

public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalCentreComparison

/-! Transport the unprojected physical strip residual and its centre
derivative. Only the tangent action on the actual embedded states is
used. No agreement of ambient normalizations off the manifold is needed. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold
open JainFirst.Floer.V4

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {B E V V' W W' H H' M N : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ V H} {I' : ModelWithCorners ℝ V' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

local notation "IB" => 𝓘(ℝ, B × E)
local notation "IW" => 𝓘(ℝ, W)
local notation "IW'" => 𝓘(ℝ, W')

/-- The ambient tube residual is the literal differential of the
inclusion applied to the two actual manifold derivatives. -/
theorem tubeAmbientResidual_embedded_eq
    (i : SmoothEmbedding I IW ∞ M W) (n : W → M)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)
    {U : Set W} (hU : IsOpen U) (hn : ContMDiffOn IW I ∞ n U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse n i)
    {Γ : B × E → M} {z : B} {x : E} (s w : B) (t : ℝ)
    (hΓ : MDifferentiableAt IB I Γ (z,x)) :
    tubeAmbientResidual ((⇑i) ∘ Γ) (fun u ↦ spatialAmbientStructure i n J (t,u))
      z s w x =
      mfderiv I IW i (Γ (z,x))
        (mfderiv IB I Γ (z,x) (s,0) +
          J.tangentEndomorphism (t,Γ (z,x)) (mfderiv IB I Γ (z,x) (w,0))) := by
  have hh (q : B × E) :
      fderiv ℝ ((⇑i) ∘ Γ) (z,x) q =
        mfderiv I IW i (Γ (z,x)) (mfderiv IB I Γ (z,x) q) := by
    have hc := mfderiv_comp (z,x) (i.contMDiff.mdifferentiableAt (by simp)) hΓ
    rw [mfderiv_eq_fderiv] at hc
    exact congrArg (fun L : (B × E) →L[ℝ] W ↦ L q) hc
  unfold tubeAmbientResidual
  rw [hh, hh]
  change (show W from mfderiv I IW i (Γ (z,x)) (mfderiv IB I Γ (z,x) (s,0))) +
    spatialAmbientStructure i n J (t,i (Γ (z,x)))
      (mfderiv I IW i (Γ (z,x)) (mfderiv IB I Γ (z,x) (w,0))) = _
  rw [spatialAmbientStructure_apply_inclusion i n J hU i.contMDiff hn hdom hleft, map_add]

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The ambient transport derivative on a genuine physical tangent
vector is exactly the coordinate change followed by the new inclusion. -/
theorem embeddedTransport_fderiv_apply_tangent
    (i : SmoothEmbedding I IW ∞ M W) (j : SmoothEmbedding I' IW' ∞ N W')
    (n : W → M) (g : M → N) (hg : ContMDiff I I' ∞ g)
    {U : Set W} (hU : IsOpen U) (hn : ContMDiffOn IW I ∞ n U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse n i)
    (y : M) (v : TangentSpace I y) :
    fderiv ℝ ((⇑j) ∘ (g ∘ n)) (i y) (mfderiv I IW i y v) =
      mfderiv I' IW' j (g y) (mfderiv I I' g y v) := by
  have hy : i y ∈ U := hdom (mem_univ y)
  have hnd := ((hn _ hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hid := i.contMDiff.mdifferentiableAt (by simp) (x := y)
  have hh := mfderiv_comp y hnd hid
  rw [show n ∘ ⇑i = id from funext hleft, mfderiv_id, hleft y] at hh
  have hLeftD : mfderiv IW I n (i y) (mfderiv I IW i y v) = v :=
    congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L v) hh.symm
  have hg' := hg.mdifferentiableAt (by simp) (x := n (i y))
  have hj' := j.contMDiff.mdifferentiableAt (by simp) (x := g (n (i y)))
  have hd := mfderiv_comp_apply (i y) hj' (hg'.comp (i y) hnd) (mfderiv I IW i y v)
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ ((⇑j) ∘ (g ∘ n)) (i y) (mfderiv I IW i y v) =
    mfderiv I' IW' j (g (n (i y)))
      (mfderiv IW I' (g ∘ n) (i y) (mfderiv I IW i y v)) at hd
  rw [mfderiv_comp_apply (i y) hg' hnd, hLeftD, hleft y] at hd
  exact hd

/-- At every smooth physical state, the two unprojected residuals are
related by the derivative of the actual coordinate change. The
manifold map is only required to intertwine the structures on physical
tangent vectors; either ambient extension is allowed. -/
theorem tubeAmbientResidual_embedded_transport_eq
    (i : SmoothEmbedding I IW ∞ M W) (j : SmoothEmbedding I' IW' ∞ N W')
    (n : W → M) (n' : W' → N) (g : M → N) (hg : ContMDiff I I' ∞ g)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)
    (K : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ) ℝ ⊤)
    {U : Set W} {U' : Set W'} (hU : IsOpen U) (hU' : IsOpen U')
    (hn : ContMDiffOn IW I ∞ n U) (hn' : ContMDiffOn IW' I' ∞ n' U')
    (hdom : MapsTo i univ U) (hdom' : MapsTo j univ U')
    (hleft : LeftInverse n i) (hleft' : LeftInverse n' j)
    {Γ : B × E → M} {z : B} {x : E} (s w : B) (t : ℝ)
    (hΓ : MDifferentiableAt IB I Γ (z,x))
    (hJ : ∀ v : TangentSpace I (Γ (z,x)),
      mfderiv I I' g (Γ (z,x)) (J.tangentEndomorphism (t,Γ (z,x)) v) =
        K.tangentEndomorphism (t,g (Γ (z,x))) (mfderiv I I' g (Γ (z,x)) v)) :
    tubeAmbientResidual ((⇑j) ∘ (g ∘ Γ)) (fun u ↦ spatialAmbientStructure j n' K (t,u))
      z s w x =
      fderiv ℝ ((⇑j) ∘ (g ∘ n)) (i (Γ (z,x)))
        (tubeAmbientResidual ((⇑i) ∘ Γ) (fun u ↦ spatialAmbientStructure i n J (t,u))
          z s w x) := by
  let y := Γ (z,x)
  have hgd := hg.mdifferentiableAt (by simp) (x := y)
  have hTrans := embeddedTransport_fderiv_apply_tangent i j n g hg hU hn hdom hleft y
  rw [tubeAmbientResidual_embedded_eq j n' K hU' hn' hdom' hleft' s w t
      (hgd.comp (z,x) hΓ),
    tubeAmbientResidual_embedded_eq i n J hU hn hdom hleft s w t hΓ,
    hTrans, mfderiv_comp_apply (z,x) hgd hΓ, mfderiv_comp_apply (z,x) hgd hΓ]
  change mfderiv I' IW' j (g y)
    (mfderiv I I' g y (mfderiv IB I Γ (z,x) (s,0)) +
      K.tangentEndomorphism (t,g y) (mfderiv I I' g y (mfderiv IB I Γ (z,x) (w,0)))) =
    mfderiv I' IW' j (g y) (mfderiv I I' g y
      (mfderiv IB I Γ (z,x) (s,0) + J.tangentEndomorphism (t,y) (mfderiv IB I Γ (z,x) (w,0))))
  have hK := hJ (mfderiv IB I Γ (z,x) (w,0))
  change mfderiv I I' g y (J.tangentEndomorphism (t,y) (mfderiv IB I Γ (z,x) (w,0))) =
    K.tangentEndomorphism (t,g y) (mfderiv I I' g y (mfderiv IB I Γ (z,x) (w,0))) at hK
  rw [map_add (mfderiv I I' g y), hK]

/-- At a zero of the residual, a varying readout contributes only its
value at the centre, even when the off-centre transport is nonlinear. -/
theorem tubeResidual_hasFDerivAt_of_moving_transport
    {r : E → W} {r' : E → W'} {L : E → W →L[ℝ] W'} {D : E →L[ℝ] W}
    (hL : DifferentiableAt ℝ L 0) (hD : HasFDerivAt r D 0) (h0 : r 0 = 0)
    (hEq : r' =ᶠ[𝓝 0] fun x ↦ L x (r x)) :
    HasFDerivAt r' ((L 0).comp D) 0 := by
  have hh := hL.hasFDerivAt.clm_apply hD
  rw [h0,
    show (fderiv ℝ L 0).flip (0 : W) = 0 by
      apply ContinuousLinearMap.ext
      intro v
      exact map_zero ((fderiv ℝ L 0) v),
    add_zero] at hh
  exact hh.congr_of_eventuallyEq hEq

/-- Differentiate the physical residual transport at a zero. This uses
the genuine derivative between the two ambient readouts, without
choosing any new compact residual or splitting an ambient normalizer. -/
theorem tubeAmbientResidual_embedded_transport_hasFDerivAt
    (i : SmoothEmbedding I IW ∞ M W) (j : SmoothEmbedding I' IW' ∞ N W')
    (n : W → M) (n' : W' → N) (g : M → N) (hg : ContMDiff I I' ∞ g)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)
    (K : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ) ℝ ⊤)
    {U : Set W} {U' : Set W'} (hU : IsOpen U) (hU' : IsOpen U')
    (hn : ContMDiffOn IW I ∞ n U) (hn' : ContMDiffOn IW' I' ∞ n' U')
    (hdom : MapsTo i univ U) (hdom' : MapsTo j univ U')
    (hleft : LeftInverse n i) (hleft' : LeftInverse n' j)
    {Γ : B × E → M} (z s w : B) (t : ℝ)
    (hΓ : ContMDiffAt IB I ∞ Γ (z,0))
    (hNear : ∀ᶠ x : E in 𝓝 0, MDifferentiableAt IB I Γ (z,x) ∧
      ∀ v : TangentSpace I (Γ (z,x)),
        mfderiv I I' g (Γ (z,x)) (J.tangentEndomorphism (t,Γ (z,x)) v) =
          K.tangentEndomorphism (t,g (Γ (z,x))) (mfderiv I I' g (Γ (z,x)) v))
    (D : E →L[ℝ] W)
    (hD : HasFDerivAt (tubeAmbientResidual ((⇑i) ∘ Γ)
      (fun u ↦ spatialAmbientStructure i n J (t,u)) z s w) D 0)
    (h0 : tubeAmbientResidual ((⇑i) ∘ Γ)
      (fun u ↦ spatialAmbientStructure i n J (t,u)) z s w 0 = 0) :
    HasFDerivAt (tubeAmbientResidual ((⇑j) ∘ (g ∘ Γ))
      (fun u ↦ spatialAmbientStructure j n' K (t,u)) z s w)
      ((fderiv ℝ ((⇑j) ∘ (g ∘ n)) (i (Γ (z,0)))).comp D) 0 := by
  let G := (⇑j) ∘ (g ∘ n)
  let val (x : E) := i (Γ (z,x))
  have hx : val 0 ∈ U := hdom (mem_univ _)
  have hgLocal : ContDiffAt ℝ ∞ G (val 0) := by
    have hh := hg.contMDiffAt.comp (val 0) ((hn _ hx).contMDiffAt (hU.mem_nhds hx))
    exact (j.contMDiff.contMDiffAt.comp _ hh).contDiffAt
  have hv : ContDiffAt ℝ ∞ val 0 :=
    (i.contMDiff.contMDiffAt.comp (z,(0 : E)) hΓ).contDiffAt.comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hL : DifferentiableAt ℝ (fun x : E ↦ fderiv ℝ G (val x)) 0 :=
    ((hgLocal.fderiv_right (m := ∞) (by simp)).comp 0 hv).differentiableAt (by simp)
  apply tubeResidual_hasFDerivAt_of_moving_transport hL hD h0
  filter_upwards [hNear] with x hx
  exact tubeAmbientResidual_embedded_transport_eq i j n n' g hg J K
    hU hU' hn hn' hdom hdom' hleft hleft' s w t hx.1 hx.2

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_embedded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_embedded_eq

/-- info: 'JainFirst.Pairwise.embeddedTransport_fderiv_apply_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.embeddedTransport_fderiv_apply_tangent

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_embedded_transport_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_embedded_transport_eq

/-- info: 'JainFirst.Pairwise.tubeResidual_hasFDerivAt_of_moving_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeResidual_hasFDerivAt_of_moving_transport

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_embedded_transport_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_embedded_transport_hasFDerivAt
