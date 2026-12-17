module

public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.DiscSobolevTriangleChart
import all JainFirst.DiscSobolevTriangleChart
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.DiscLinearizationTrine

/-!
# A literal smooth nonlinear fibre tube on each round trine disc

The normalized finite-dimensional flattening is the exact trine moment
equation, with the cyclic right-inverse family along the boundary. Its
inverse exists on one uniform fibre ball over the entire closed disc.
After the actual ambient rotation and product affine change of coordinates
this gives a smooth physical tube satisfying the actual nonlinear boundary,
not only its derivative.
-/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 4000000

local notation "V" => TrineComplexCoordinates
local notation "W" => ℂ × ℝ

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The actual smooth axial flattening, normalized to identity vertical
derivative. It is defined on the whole finite-dimensional product. -/
def roundTrineDiscFlattening (i : Fin 3) (z : ℂ × V) : V :=
  z.2 + rotatedMomentRightInverse i z.1
    (triangleChartMoment i (triangleDiscCoordinates i z.1 + z.2) -
      triangleChartMoment i (triangleDiscCoordinates i z.1) -
      fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i z.1) z.2)

theorem contDiff_roundTrineDiscFlattening (i : Fin 3) :
    ContDiff ℝ ∞ (roundTrineDiscFlattening i) := by
  let m := triangleChartMoment i
  let b := triangleDiscCoordinates i
  have hb : ContDiff ℝ ∞ b := (differentiable_triangleDiscCoordinates i).contDiff.restrict_scalars ℝ
  have hR : ContDiff ℝ ∞ (rotatedMomentRightInverse i) :=
    contDiff_const.clm_comp contDiff_momentRightInverse
  have hM : ContDiff ℝ ∞ m := contDiff_triangleChartMoment i
  have hb' : ContDiff ℝ ∞ (fun z : ℂ × V ↦ b z.1) := hb.comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun z : ℂ × V ↦ fderiv ℝ m (b z.1)) :=
    (hM.fderiv_right (by simp)).comp hb'
  show ContDiff ℝ ∞ (fun z : ℂ × V ↦ z.2 + rotatedMomentRightInverse i z.1
    (m (b z.1 + z.2) - m (b z.1) - fderiv ℝ m (b z.1) z.2))
  exact contDiff_snd.add ((hR.comp contDiff_fst).clm_apply
    (((hM.comp (hb'.add contDiff_snd)).sub (hM.comp hb')).sub (hd.clm_apply contDiff_snd)))

theorem roundTrineDiscFlattening_zero (i : Fin 3) (z : ℂ) :
    roundTrineDiscFlattening i (z, 0) = 0 := by
  simp [roundTrineDiscFlattening]

theorem hasFDerivAt_roundTrineDiscFlattening_vertical_zero (i : Fin 3) (z : ℂ) :
    HasFDerivAt (fun v : V ↦ roundTrineDiscFlattening i (z, v))
      (ContinuousLinearMap.id ℝ V) 0 := by
  let m := triangleChartMoment i
  let b := triangleDiscCoordinates i z
  let D := fderiv ℝ m b
  have hm : ContDiff ℝ ∞ m := contDiff_triangleChartMoment i
  have hM : HasFDerivAt (fun v : V ↦ m (b + v)) D 0 := by
    have h : HasFDerivAt m D ((fun v : V ↦ b + v) 0) := by
      simpa only [add_zero] using ((hm.differentiable (by simp)) b).hasFDerivAt
    simpa only [Function.comp_def, Pi.add_apply, id_eq, zero_add,
      ContinuousLinearMap.comp_id] using h.comp 0
      ((hasFDerivAt_const b (0 : V)).add (hasFDerivAt_id 0))
  have h₂ : HasFDerivAt (fun v : V ↦ m (b + v) - m b - D v) (0 : V →L[ℝ] W) 0 := by
    simpa only [sub_self, Pi.sub_def] using (hM.sub_const (m b)).sub D.hasFDerivAt
  simpa only [roundTrineDiscFlattening, m, b, D, ContinuousLinearMap.comp_zero,
    add_zero, Function.comp_def, Pi.add_def, id_eq] using
    (hasFDerivAt_id (0 : V)).add ((rotatedMomentRightInverse i z).hasFDerivAt.comp 0 h₂)

/-- On the boundary the flattened trace is exactly tangent if and only
if the displaced point lies on the actual curved trine. -/
theorem roundTrineDiscFlattening_boundary (i : Fin 3) (w : Circle) (v : V) :
    fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)
      (roundTrineDiscFlattening i (w, v)) = triangleChartMoment i (triangleDiscCoordinates i w + v) := by
  let m := triangleChartMoment i
  let b := triangleDiscCoordinates i w
  let D := fderiv ℝ m b
  change D (v + rotatedMomentRightInverse i w (m (b + v) - m b - D v)) = m (b + v)
  have h := rotatedMomentRightInverse_boundary i w
  change D.comp (rotatedMomentRightInverse i w) = ContinuousLinearMap.id ℝ W at h
  have h₀ : m b = 0 := triangleChartMoment_boundary i w
  rw [map_add, ← ContinuousLinearMap.comp_apply, h, ContinuousLinearMap.id_apply, h₀]
  abel

/-- A common smooth inverse fibre chart over the entire native closed disc.
Its forward map is the exact normalized flattening, so this same inverse
can be read from the nonlinear Sobolev graph chart. -/
theorem exists_roundTrineDiscFlatteningInverse (i : Fin 3) :
    ∃ (e : OpenPartialHomeomorph (ℂ × V) (ℂ × V)) (U : Set ℂ) (r : ℝ),
      0 < r ∧ IsOpen U ∧ closedDisc ⊆ U ∧ U ×ˢ ball (0 : V) r ⊆ e.target ∧
      closedDisc ×ˢ ({0} : Set V) ⊆ e.source ∧
      (∀ p : ℂ × V, e p = (p.1, roundTrineDiscFlattening i p)) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have hc : ∀ z ∈ closedDisc, fiberDerivative (roundTrineDiscFlattening i) (z, 0) = 1 := by
    intro z _
    have hd := hasFDerivAt_fiberDerivative (roundTrineDiscFlattening i) (p := (z, 0))
      ((contDiff_roundTrineDiscFlattening i).differentiable (by simp) _)
    exact hd.unique (hasFDerivAt_roundTrineDiscFlattening_vertical_zero i z)
  obtain ⟨e, U, r, hr, hU, hK, hB, hS, _, he, heC⟩ :=
    exists_compact_fibreCoordinateInverse (roundTrineDiscFlattening i) (isCompact_closedBall (0 : ℂ) 1)
      isOpen_univ (contDiff_roundTrineDiscFlattening i).contDiffOn (subset_univ _)
      (roundTrineDiscFlattening_zero i) hc (r₀ := 1) one_pos
  exact ⟨e, U, r, hr, hU, hK, hB, hS, he, heC⟩

/-- The actual physical round-trine tube, in a single uniform ball, preserves
the literal boundary condition fibrewise, is injective on each fibre and
has the exact affine reference disc as its zero section. -/
theorem exists_roundTrineDiscPhysicalTube (i : Fin 3) (g : TriangleRotationGroup) :
    ∃ (r : ℝ) (t : ℂ × V → TrineProduct),
      0 < r ∧ ContMDiffOn 𝓘(ℝ, ℂ × V) triangleModel ∞ t (closedDisc ×ˢ ball (0 : V) r) ∧
      (∀ z ∈ closedDisc, t (z, 0) =
        triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z))) ∧
      (∀ z ∈ closedDisc, InjOn (fun v : V ↦ t (z, v)) (ball 0 r)) ∧
      ∀ (w : Circle) (v : V), v ∈ ball 0 r →
        (t (w, v) ∈ triangle ↔ v ∈ triangleTangentPlanesOf (triangleFactorRotation i) w) := by
  obtain ⟨e, U, r, hr, _, hU, hT, hS, he, heC⟩ := exists_roundTrineDiscFlatteningInverse i
  let ψ := trineRotatedAffineChart i g
  let b := triangleDiscCoordinates i
  let t (p : ℂ × V) := ψ.symm (b p.1 + (e.symm p).2)
  have hTarget (y : V) : y ∈ ψ.target := by
    rw [trineRotatedAffineChart_target]
    exact mem_univ _
  have htgt (z : ℂ) (hz : z ∈ closedDisc) (v : V) (hv : v ∈ ball 0 r) : (z, v) ∈ e.target :=
    hT ⟨hU hz, hv⟩
  have hleft (p : ℂ × V) (hp : p ∈ e.target) : (e.symm p).1 = p.1 := by
    have h := e.right_inv hp
    rw [he] at h
    have hh := congrArg (fun q : ℂ × V ↦ q.1) h
    exact hh
  have hSS : closedDisc ×ˢ ball (0 : V) r ⊆ e.target := fun _ h ↦ htgt _ h.1 _ h.2
  have hBS : ContDiffOn ℝ ∞ (fun p : ℂ × V ↦ b p.1 + (e.symm p).2)
      (closedDisc ×ˢ ball (0 : V) r) := by
    have hb : ContDiff ℝ ∞ b := (differentiable_triangleDiscCoordinates i).contDiff.restrict_scalars ℝ
    exact (hb.comp contDiff_fst).contDiffOn.add ((heC.mono hSS).snd)
  refine ⟨r, t, hr, ψ.symm.contMDiffOn.comp hBS.contMDiffOn (fun _ _ ↦ hTarget _), ?_, ?_, ?_⟩
  · intro z hz
    have he₀ := e.left_inv (hS (show (z, (0 : V)) ∈ closedDisc ×ˢ ({0} : Set V) from ⟨hz, rfl⟩))
    rw [he, roundTrineDiscFlattening_zero] at he₀
    change ψ.symm (b z + (e.symm (z, 0)).2) = _
    rw [he₀, add_zero]
    have h := trineRotatedAffineChart_rotatedModel i g z
    change ψ (triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z))) = b z at h
    rw [← h]
    exact ψ.left_inv (rotatedModel_mem_trineRotatedAffineChart i g z)
  · intro z hz v hv v' hv' h
    have hs : b z + (e.symm (z, v)).2 = b z + (e.symm (z, v')).2 := by
      have hh := congrArg (fun p : TrineProduct ↦ ψ p) h
      change ψ (ψ.symm (b z + (e.symm (z, v)).2)) = ψ (ψ.symm (b z + (e.symm (z, v')).2)) at hh
      exact (ψ.right_inv (hTarget (b z + (e.symm (z, v)).2))).symm.trans
        (hh.trans (ψ.right_inv (hTarget (b z + (e.symm (z, v')).2))))
    have heq : e.symm (z, v) = e.symm (z, v') := Prod.ext
      ((hleft _ (htgt _ hz _ hv)).trans (hleft _ (htgt _ hz _ hv')).symm) (add_left_cancel hs)
    exact congrArg Prod.snd (e.symm.injOn (htgt _ hz _ hv) (htgt _ hz _ hv') heq)
  · intro w v hv
    let p : ℂ × V := (w, v)
    have hp : p ∈ e.target :=
      htgt _ (sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 w.norm_coe)) _ hv
    have h := e.right_inv hp
    rw [he] at h
    have hf : roundTrineDiscFlattening i (w, (e.symm p).2) = v := by
      have hs₁ := congrArg (fun q : ℂ × V ↦ q.1) h
      have hs₂ := congrArg (fun q : ℂ × V ↦ q.2) h
      have heq : e.symm p = ((w : ℂ), (e.symm p).2) := Prod.ext hs₁ rfl
      exact (congrArg (roundTrineDiscFlattening i) heq.symm).trans hs₂
    change ψ.symm (b w + (e.symm p).2) ∈ triangle ↔ _
    rw [trineRotatedAffineChart_symm_mem_triangle i g, ← roundTrineDiscFlattening_boundary i w, hf,
      ← triangleChartTangent_boundary]
    rfl

end JainFirst.PaperFaithful.Pearl2
