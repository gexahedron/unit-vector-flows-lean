module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Smooth actual two-sided cobordism displacements

The two fixed smooth branes may be noncompact. Smooth ambient retractions
are needed only near the compact images of the two boundary curves. The
quadratic correction below has zero first derivative at zero displacement,
yet at each literal boundary it takes tangent displacements exactly into
the corresponding curved brane. No autonomous, Fredholm, regularity or
Fredholm-kernel hypothesis is used in this geometric construction.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

section AmbientReadout

variable {E W H N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [Nonempty N]

/-- Around a compact part of a smooth embedded, possibly noncompact brane,
a globally smooth ambient readout agrees on an open neighbourhood with a
genuine smooth tubular retraction onto that brane. -/
theorem exists_cobordismFixedBoundary_ambientRetraction_readout
    (e : SmoothEmbedding I 𝓘(ℝ, W) ∞ N W) {K : Set W} (hK : IsCompact K)
    (hKe : K ⊆ range e) :
    ∃ (U : Set W) (r : W → N) (ρ : W → W),
      IsOpen U ∧ K ⊆ U ∧ ContMDiffOn 𝓘(ℝ, W) I ∞ r U ∧
        (∀ x, r (e x) = x) ∧ ContDiff ℝ ∞ ρ ∧ EqOn ρ (e ∘ r) U := by
  obtain ⟨O, hO, heO, _, r, hr, hid⟩ :=
    e.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  obtain ⟨U, hU, hKU, hUO⟩ := hK.exists_isOpen_closure_subset
    ((hO.mem_nhdsSet.2 (hKe.trans heO)))
  obtain ⟨χ, hχ, _, hsupp, hχone⟩ :=
    (isClosed_closure (s := U)).exists_contMDiff_tsupport_subset_eq_one_iff
      (I := 𝓘(ℝ, W)) hO hUO
  have he : ContDiffOn ℝ ∞ (e ∘ r) O :=
    (e.contMDiff.comp_contMDiffOn hr).contDiffOn
  let ρ (x : W) := χ x • e (r x)
  refine ⟨U, r, ρ, hU, hKU, hr.mono (subset_closure.trans hUO), hid,
    he.contDiff_smul_of_tsupport_subset hO hχ.contDiff.contDiffOn hsupp, fun x hx ↦ ?_⟩
  change χ x • e (r x) = e (r x)
  rw [(hχone x).mp (subset_closure hx), one_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [I.Boundaryless]
  [IsManifold I ∞ N] [Nonempty N] in
/-- The ambient readout fixes the derivative in every genuine tangent
direction at an embedded point where it reads the retraction. -/
theorem cobordismFixedBoundary_ambientRetraction_tangent
    (e : SmoothEmbedding I 𝓘(ℝ, W) ∞ N W) {U : Set W} (hU : IsOpen U)
    (r : W → N) (hid : ∀ x, r (e x) = x) (ρ : W → W) (hρ : ContDiff ℝ ∞ ρ)
    (hEq : EqOn ρ (e ∘ r) U) {x : N} (hx : e x ∈ U) (v : TangentSpace I x) :
    fderiv ℝ ρ (e x) (mfderiv I 𝓘(ℝ, W) e x v) =
      mfderiv I 𝓘(ℝ, W) e x v := by
  have hG : (ρ ∘ e) =ᶠ[𝓝 x] e := by
    filter_upwards [e.contMDiff.continuous.continuousAt.eventually (hU.mem_nhds hx)] with y hy
    change ρ (e y) = e y
    rw [hEq hy, Function.comp_apply, hid y]
  have h := mfderiv_comp_apply x ((hρ.differentiable (by simp) _).mdifferentiableAt)
    (e.contMDiff.mdifferentiableAt (by simp)) v
  rw [hG.mfderiv_eq, mfderiv_eq_fderiv] at h
  change mfderiv I 𝓘(ℝ, W) e x v = fderiv ℝ ρ (e x) (mfderiv I 𝓘(ℝ, W) e x v) at h
  exact h.symm

end AmbientReadout

section Displacements

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Subtract the constant and linear terms from the literal retraction. -/
def cobordismFixedBoundaryBend (ρ : W → W) (x y : W) : W :=
  ρ (x + y) - ρ x - fderiv ℝ ρ x y

theorem contDiff_cobordismFixedBoundaryBend (ρ : W → W) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun xy : W × W ↦ cobordismFixedBoundaryBend ρ xy.1 xy.2) :=
  ((hρ.comp (contDiff_fst.add contDiff_snd)).sub (hρ.comp contDiff_fst)).sub
    (((contDiff_infty_iff_fderiv.1 hρ).2.comp contDiff_fst).clm_apply contDiff_snd)

private theorem hasFDerivAt_cobordismFixedBoundaryBend_zero
    (ρ : W → W) (hρ : ContDiff ℝ ∞ ρ) (x : W) (e : E →L[ℝ] W) :
    HasFDerivAt (fun v : E ↦ cobordismFixedBoundaryBend ρ x (e v)) (0 : E →L[ℝ] W) 0 := by
  have h₀ : HasFDerivAt (fun v : E ↦ ρ (x + e v)) ((fderiv ℝ ρ x).comp e) 0 := by
    have h := ((hρ.differentiable (by simp) (x + e 0)).hasFDerivAt.comp (0 : E)
      (e.hasFDerivAt.const_add x))
    have heq : ρ ∘ (fun v : E ↦ x + e v) = (fun v : E ↦ ρ (x + e v)) := rfl
    simpa only [map_zero, add_zero, heq] using h
  have h := (h₀.sub (hasFDerivAt_const (ρ x) (0 : E))).sub
    ((fderiv ℝ ρ x).comp e).hasFDerivAt
  have heq : ((fun v : E ↦ ρ (x + e v)) - (fun _ : E ↦ ρ x) -
      ⇑((fderiv ℝ ρ x).comp e)) = (fun v : E ↦ cobordismFixedBoundaryBend ρ x (e v)) := rfl
  simpa only [heq, sub_zero, sub_self] using h

/-- Finite input features: actual strip time, the ambient stripe centre and
its physical tangent frame. The last argument of the tube is the displacement. -/
abbrev CobordismFixedBoundaryFeatures (E W : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  ℝ × (W × (E →L[ℝ] W))

/-- The two exact fixed-side corrections vary smoothly in time. They vanish
to first order, so the original centre frame is unchanged. -/
def cobordismFixedBoundaryAmbientTube (ρ₀ ρ₁ : W → W)
    (p : CobordismFixedBoundaryFeatures E W × E) : W :=
  let t := p.1.1
  let x := p.1.2.1
  let y := p.1.2.2 p.2
  x + y + (1 - t) • cobordismFixedBoundaryBend ρ₀ x y +
    t • cobordismFixedBoundaryBend ρ₁ x y

theorem contDiff_cobordismFixedBoundaryAmbientTube {ρ₀ ρ₁ : W → W}
    (h₀ : ContDiff ℝ ∞ ρ₀) (h₁ : ContDiff ℝ ∞ ρ₁) :
    ContDiff ℝ ∞ (cobordismFixedBoundaryAmbientTube (E := E) ρ₀ ρ₁) := by
  unfold cobordismFixedBoundaryAmbientTube
  let x : CobordismFixedBoundaryFeatures E W × E → W := fun p ↦ p.1.2.1
  let y : CobordismFixedBoundaryFeatures E W × E → W := fun p ↦ p.1.2.2 p.2
  let t : CobordismFixedBoundaryFeatures E W × E → ℝ := fun p ↦ p.1.1
  have hx : ContDiff ℝ ∞ x := contDiff_fst.snd.fst
  have hy : ContDiff ℝ ∞ y := contDiff_fst.snd.snd.clm_apply contDiff_snd
  have ht : ContDiff ℝ ∞ t := contDiff_fst.fst
  exact ((hx.add hy).add ((contDiff_const.sub ht).smul
    ((contDiff_cobordismFixedBoundaryBend ρ₀ h₀).comp (hx.prodMk hy)))).add
    (ht.smul ((contDiff_cobordismFixedBoundaryBend ρ₁ h₁).comp (hx.prodMk hy)))

@[simp] theorem cobordismFixedBoundaryAmbientTube_zero (ρ₀ ρ₁ : W → W)
    (p : CobordismFixedBoundaryFeatures E W) :
    cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ (p, 0) = p.2.1 := by
  simp [cobordismFixedBoundaryAmbientTube, cobordismFixedBoundaryBend]

/-- The tube's exact native first jet is the original tangent frame. -/
theorem hasFDerivAt_cobordismFixedBoundaryAmbientTube_zero {ρ₀ ρ₁ : W → W}
    (h₀ : ContDiff ℝ ∞ ρ₀) (h₁ : ContDiff ℝ ∞ ρ₁) (p : CobordismFixedBoundaryFeatures E W) :
    HasFDerivAt (fun v : E ↦ cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ (p, v)) p.2.2 0 := by
  have hL := hasFDerivAt_cobordismFixedBoundaryBend_zero ρ₀ h₀ p.2.1 p.2.2
  have hR := hasFDerivAt_cobordismFixedBoundaryBend_zero ρ₁ h₁ p.2.1 p.2.2
  have h := ((p.2.2.hasFDerivAt.const_add p.2.1).add
    (hL.const_smul (1 - p.1))).add (hR.const_smul p.1)
  have heq : (fun v : E ↦ p.2.1 + p.2.2 v) +
      (1 - p.1) • (fun v : E ↦ cobordismFixedBoundaryBend ρ₀ p.2.1 (p.2.2 v)) +
      p.1 • (fun v : E ↦ cobordismFixedBoundaryBend ρ₁ p.2.1 (p.2.2 v)) =
      (fun v : E ↦ cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ (p, v)) := rfl
  simpa only [heq, smul_zero, add_zero] using h

/-- The zero-time tube maps the lower tangent displacement to the literal
retraction of its affine displacement. -/
theorem cobordismFixedBoundaryAmbientTube_lower (ρ₀ ρ₁ : W → W) (x : W)
    (e : E →L[ℝ] W) (v : E) (h₀ : ρ₀ x = x) (h₁ : fderiv ℝ ρ₀ x (e v) = e v) :
    cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ ((0, x, e), v) = ρ₀ (x + e v) := by
  simp only [cobordismFixedBoundaryAmbientTube, sub_zero, one_smul, zero_smul, add_zero,
    cobordismFixedBoundaryBend, h₀, h₁]
  abel

/-- The time-one tube maps the upper tangent displacement to the literal
retraction of its affine displacement. -/
theorem cobordismFixedBoundaryAmbientTube_upper (ρ₀ ρ₁ : W → W) (x : W)
    (e : E →L[ℝ] W) (v : E) (h₀ : ρ₁ x = x) (h₁ : fderiv ℝ ρ₁ x (e v) = e v) :
    cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ ((1, x, e), v) = ρ₁ (x + e v) := by
  simp only [cobordismFixedBoundaryAmbientTube, sub_self, zero_smul, one_smul, add_zero,
    cobordismFixedBoundaryBend, h₀, h₁]
  abel

end Displacements

end JainFirst.Pairwise
