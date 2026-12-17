module

public import JainFirst.Floer.MinimalDiscSourceGeometry

/-!
# Three independent reparametrization directions of a simple disc

The two real centre directions and one rotation direction are the velocities
of the explicit Möbius and rotation formulas. Their pushforward by a simple
disc is injective. The realization by closed-disc automorphisms is proved
separately. No smooth action on the full W¹ᵖ mapping space is assumed.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace DiscAutomorphism

/-- The infinitesimal automorphism field with centre and rotation parameters. -/
@[expose] def infinitesimalField (a : ℂ × ℝ) (z : ℂ) : ℂ :=
  a.1 + (a.2 : ℂ) * Complex.I * z - (starRingEnd ℂ) a.1 * z ^ 2

/-- The rational and rotational path giving the infinitesimal automorphism field. -/
@[expose] def infinitesimalPath (a : ℂ × ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((t : ℂ) * (a.2 : ℂ) * Complex.I) *
    ((z + (t : ℂ) * a.1) / (1 + (t : ℂ) * (starRingEnd ℂ) a.1 * z))

/-- The path starts at the identity. -/
@[simp] theorem infinitesimalPath_zero (a : ℂ × ℝ) (z : ℂ) :
    infinitesimalPath a 0 z = z := by
  simp [infinitesimalPath]

/-- At each source point the velocity of the actual path is the polynomial field. -/
theorem hasDerivAt_infinitesimalPath (a : ℂ × ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ infinitesimalPath a t z) (infinitesimalField a z) 0 := by
  have hr : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
    simpa only [Complex.ofReal_one, id_eq] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hrot := ((hr.mul_const (a.2 : ℂ)).mul_const Complex.I).cexp
  have hnum := (hr.mul_const a.1).const_add z
  have hden := ((hr.mul_const ((starRingEnd ℂ) a.1)).mul_const z).const_add 1
  unfold infinitesimalPath
  refine (hrot.mul (hnum.div hden (by simp))).congr_deriv ?_
  simp [infinitesimalField, Pi.div_apply]
  ring

end DiscAutomorphism

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {L : Set M} {u : Disc I L}

/-- The tangent vectors of the three source parameters, pushed along the
actual map into its tangent bundle. -/
@[expose] def Disc.infinitesimalReparametrization (u : Disc I L) (a : ℂ × ℝ)
    (z : openDisc) : TangentSpace I (u z) :=
  mfderiv 𝓘(ℝ, ℂ) I u z (DiscAutomorphism.infinitesimalField a z)

/-- The three dimensional infinitesimal orbit of any simple native disc is
injective, independently of target regularity. -/
theorem Disc.Simple.injective_infinitesimalReparametrization (hu : u.Simple) :
    Injective u.infinitesimalReparametrization := by
  intro a b hab
  have hgood : EqOn (DiscAutomorphism.infinitesimalField a)
      (DiscAutomorphism.infinitesimalField b) u.interiorInjectivePoints := by
    intro w hw
    exact hw.2.1 (congrFun hab (⟨w, hw.1⟩ : openDisc))
  have hc (p : ℂ × ℝ) : Continuous (DiscAutomorphism.infinitesimalField p) := by
    unfold DiscAutomorphism.infinitesimalField
    fun_prop
  have hclosure : closedDisc ⊆ closure u.interiorInjectivePoints := by
    change closedBall (0 : ℂ) 1 ⊆ closure u.interiorInjectivePoints
    rw [← closure_ball _ (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact closure_minimal hu isClosed_closure
  have h := hgood.of_subset_closure (hc a).continuousOn (hc b).continuousOn
    (fun _ hw ↦ ball_subset_closedBall hw.1) hclosure
  have ha : a.1 = b.1 := by
    simpa [DiscAutomorphism.infinitesimalField] using h (show (0 : ℂ) ∈ closedDisc by simp)
  have hb : a.2 = b.2 := by
    have he := h (show (1 : ℂ) ∈ closedDisc by simp)
    simp only [DiscAutomorphism.infinitesimalField, one_pow, mul_one, ha] at he
    have hd := congrArg Complex.im he
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_one, zero_mul, add_zero] at hd
    linarith
  exact Prod.ext ha hb

/-- The pushed-forward field is the derivative of the reparametrization
formula at each interior source point. -/
theorem Disc.mfderiv_infinitesimalPath (u : Disc I L) (a : ℂ × ℝ) (z : openDisc) :
    mfderiv 𝓘(ℝ) I (fun t : ℝ ↦ u (DiscAutomorphism.infinitesimalPath a t z)) 0 (1 : ℝ) =
      u.infinitesimalReparametrization a z := by
  let f := fun t : ℝ ↦ DiscAutomorphism.infinitesimalPath a t z
  have hf0 : f 0 = z := DiscAutomorphism.infinitesimalPath_zero a z
  have hf := (DiscAutomorphism.hasDerivAt_infinitesimalPath a z).hasFDerivAt
  have hD : closedDisc ∈ 𝓝 (z : ℂ) :=
    mem_of_superset (isOpen_ball.mem_nhds z.property) ball_subset_closedBall
  have hu := (u.smooth z (ball_subset_closedBall z.property)).contMDiffAt hD
  have hf' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) f 0 :=
    hf.differentiableAt.mdifferentiableAt
  change mfderiv 𝓘(ℝ) I (u ∘ f) 0 (1 : ℝ) = _
  have hvel : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f 0 (1 : ℝ) =
      DiscAutomorphism.infinitesimalField a z := by
    change mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ DiscAutomorphism.infinitesimalPath a t z)
      0 (1 : ℝ) = _
    rw [mfderiv_eq_fderiv, hf.fderiv]
    change (1 : ℝ) • DiscAutomorphism.infinitesimalField a z = _
    exact one_smul ℝ _
  calc
    _ = mfderiv 𝓘(ℝ, ℂ) I u z (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f 0 (1 : ℝ)) :=
      mfderiv_comp_apply_of_eq 0 (hu.mdifferentiableAt (by simp)) hf' hf0 (1 : ℝ)
    _ = _ := congrArg (mfderiv 𝓘(ℝ, ℂ) I u z) hvel

end JainFirst.Floer
