module

public import JainFirst.Pairwise.TrineAngleChart

@[expose] public section
/-!
# The actual smooth normal shear for the trine chart

This file constructs the inverse shear and proves preservation of the
canonical symplectic bilinear form by its actual Frechet derivative.
It does not assume that the graph is Lagrangian.
-/

namespace JainFirst.Pairwise.TrineAngles

noncomputable section
open scoped ContDiff

abbrev Plane := ℝ × ℝ
abbrev NormalSpace := Plane × Plane

def angleMap (z : Plane) : Plane := (X z.1 z.2, Y z.1 z.2)
def normalShear (z : NormalSpace) : NormalSpace := (z.1 - angleMap z.2, z.2)
def normalShearInv (z : NormalSpace) : NormalSpace := (z.1 + angleMap z.2, z.2)
def normalDomain : Set NormalSpace := {z | z.2 ∈ domain}

theorem normalShear_left_inverse : Function.LeftInverse normalShearInv normalShear := by
  intro z
  simp [normalShear, normalShearInv]

theorem normalShear_right_inverse : Function.RightInverse normalShearInv normalShear := by
  intro z
  simp [normalShear, normalShearInv]

theorem normalShear_graph (z : Plane) : normalShear (angleMap z, z) = (0, z) := by
  simp [normalShear]

theorem normalShearInv_opposite_graph (z : Plane) : normalShearInv (-angleMap z, z) = (0, z) := by
  simp [normalShearInv]

theorem normalShear_zero_momenta (z : Plane) : normalShear (z, 0) = (z, 0) := by
  obtain ⟨hx, hy⟩ := angles_at_origin
  simp [normalShear, angleMap, hx, hy]

theorem contDiffAt_angleMap {z : Plane} (hz : z ∈ domain) :
    ContDiffAt ℝ ∞ angleMap z :=
  (contDiffAt_X hz).prodMk (contDiffAt_Y hz)

theorem contDiffAt_normalShear {z : NormalSpace} (hz : z.2 ∈ domain) :
    ContDiffAt ℝ ∞ normalShear z := by
  exact (contDiffAt_fst.sub ((contDiffAt_angleMap hz).comp z contDiffAt_snd)).prodMk
    contDiffAt_snd

theorem contDiffAt_normalShearInv {z : NormalSpace} (hz : z.2 ∈ domain) :
    ContDiffAt ℝ ∞ normalShearInv z := by
  exact (contDiffAt_fst.add ((contDiffAt_angleMap hz).comp z contDiffAt_snd)).prodMk
    contDiffAt_snd

theorem isOpen_normalDomain : IsOpen normalDomain := by
  have h : Continuous (fun z : NormalSpace ↦ discriminant z.2.1 z.2.2) := by
    dsimp [discriminant]; fun_prop
  change IsOpen {z : NormalSpace | 0 < discriminant z.2.1 z.2.2}
  exact isOpen_lt continuous_const h

/-- A genuine local chart, with the displayed inverse and open source/target. -/
def normalShearChart : OpenPartialHomeomorph NormalSpace NormalSpace where
  toFun := normalShear
  invFun := normalShearInv
  source := normalDomain
  target := normalDomain
  map_source' _ hz := hz
  map_target' _ hz := hz
  left_inv' z _ := normalShear_left_inverse z
  right_inv' z _ := normalShear_right_inverse z
  open_source := isOpen_normalDomain
  open_target := isOpen_normalDomain
  continuousOn_toFun := fun _ hz ↦ (contDiffAt_normalShear hz).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hz ↦ (contDiffAt_normalShearInv hz).continuousAt.continuousWithinAt

theorem angleMap_even (z : Plane) : angleMap (-z) = angleMap z := by
  exact Prod.ext (X_even z.1 z.2) (Y_even z.1 z.2)

/-- Compatibility with the normal-coordinate part of the antipodal involution. -/
theorem normalShear_flip_momenta (z : NormalSpace) :
    normalShear (z.1, -z.2) = ((normalShear z).1, -(normalShear z).2) := by
  simp [normalShear, angleMap_even]

theorem fderiv_X_cross {z : Plane} (hz : z ∈ domain) :
    (fderiv ℝ (fun w : Plane ↦ X w.1 w.2) z) (0, 1) =
      (z.2 - z.1) / (2 * B z.1 z.2 * (1 - (z.1 + z.2) ^ 2)) := by
  have hx := (contDiffAt_X hz).differentiableAt (by simp)
  have hc : HasDerivAt (fun t : ℝ ↦ (z.1, t)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hd := hx.hasFDerivAt.comp_hasDerivAt z.2 hc
  exact hd.unique (hasDerivAt_X_s hz)

theorem fderiv_Y_cross {z : Plane} (hz : z ∈ domain) :
    (fderiv ℝ (fun w : Plane ↦ Y w.1 w.2) z) (1, 0) =
      (z.2 - z.1) / (2 * B z.1 z.2 * (1 - (z.1 + z.2) ^ 2)) := by
  have hy := (contDiffAt_Y hz).differentiableAt (by simp)
  have hc : HasDerivAt (fun t : ℝ ↦ (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hd := hy.hasFDerivAt.comp_hasDerivAt z.1 hc
  exact hd.unique (hasDerivAt_Y_r hz)

theorem fderiv_angleMap_cross {z : Plane} (hz : z ∈ domain) :
    ((fderiv ℝ angleMap z) (0, 1)).1 = ((fderiv ℝ angleMap z) (1, 0)).2 := by
  have hx := (contDiffAt_X hz).differentiableAt (by simp)
  have hy := (contDiffAt_Y hz).differentiableAt (by simp)
  unfold angleMap
  rw [(hx.hasFDerivAt.prodMk hy.hasFDerivAt).fderiv]
  exact (fderiv_X_cross hz).trans (fderiv_Y_cross hz).symm

theorem symmetric_pairing (D : Plane →L[ℝ] Plane)
    (hD : (D (0, 1)).1 = (D (1, 0)).2) (u v : Plane) :
    (D u).1 * v.1 + (D u).2 * v.2 = u.1 * (D v).1 + u.2 * (D v).2 := by
  have hexp (w : Plane) : D w = w.1 • D (1, 0) + w.2 • D (0, 1) := by
    calc
      D w = D (w.1 • (1, 0) + w.2 • (0, 1)) := by congr 1; ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul]
  rw [hexp u, hexp v]
  change (u.1 * (D (1, 0)).1 + u.2 * (D (0, 1)).1) * v.1 +
      (u.1 * (D (1, 0)).2 + u.2 * (D (0, 1)).2) * v.2 =
    u.1 * (v.1 * (D (1, 0)).1 + v.2 * (D (0, 1)).1) +
      u.2 * (v.1 * (D (1, 0)).2 + v.2 * (D (0, 1)).2)
  rw [hD]
  ring

def canonicalForm (u v : NormalSpace) : ℝ :=
  u.1.1 * v.2.1 + u.1.2 * v.2.2 - u.2.1 * v.1.1 - u.2.2 * v.1.2

def shearDerivative (D : Plane →L[ℝ] Plane) : NormalSpace →L[ℝ] NormalSpace :=
  ((ContinuousLinearMap.fst ℝ Plane Plane) -
    D.comp (ContinuousLinearMap.snd ℝ Plane Plane)).prod (ContinuousLinearMap.snd ℝ Plane Plane)

theorem hasFDerivAt_normalShear {z : NormalSpace} (hz : z.2 ∈ domain) :
    HasFDerivAt normalShear (shearDerivative (fderiv ℝ angleMap z.2)) z := by
  have hg := (contDiffAt_angleMap hz).differentiableAt (by simp)
  exact (hasFDerivAt_fst.sub (hg.hasFDerivAt.comp z hasFDerivAt_snd)).prodMk hasFDerivAt_snd

theorem shearDerivative_preserves (D : Plane →L[ℝ] Plane)
    (hD : (D (0, 1)).1 = (D (1, 0)).2) (u v : NormalSpace) :
    canonicalForm (shearDerivative D u) (shearDerivative D v) = canonicalForm u v := by
  have hs := symmetric_pairing D hD u.2 v.2
  change canonicalForm (u.1 - D u.2, u.2) (v.1 - D v.2, v.2) = canonicalForm u v
  dsimp [canonicalForm]
  nlinarith [hs]

/-- The pullback identity uses the actual derivative of the actual smooth shear. -/
theorem normalShear_symplectic {z : NormalSpace} (hz : z.2 ∈ domain) (u v : NormalSpace) :
    canonicalForm ((fderiv ℝ normalShear z) u) ((fderiv ℝ normalShear z) v) =
      canonicalForm u v := by
  rw [(hasFDerivAt_normalShear hz).fderiv]
  exact shearDerivative_preserves _ (fderiv_angleMap_cross hz) u v

theorem hasFDerivAt_normalShearInv {z : NormalSpace} (hz : z.2 ∈ domain) :
    HasFDerivAt normalShearInv (shearDerivative (-fderiv ℝ angleMap z.2)) z := by
  have hg := (contDiffAt_angleMap hz).differentiableAt (by simp)
  have hd := (hasFDerivAt_fst.add (hg.hasFDerivAt.comp z hasFDerivAt_snd)).prodMk
    hasFDerivAt_snd
  have he : shearDerivative (-fderiv ℝ angleMap z.2) =
      ((ContinuousLinearMap.fst ℝ Plane Plane) +
        (fderiv ℝ angleMap z.2).comp (ContinuousLinearMap.snd ℝ Plane Plane)).prod
          (ContinuousLinearMap.snd ℝ Plane Plane) := by
    ext <;> simp [shearDerivative]
  rw [he]
  exact hd

/-- The opposite clean circle has corrections -X,-Y and uses the inverse shear. -/
theorem normalShearInv_symplectic {z : NormalSpace} (hz : z.2 ∈ domain) (u v : NormalSpace) :
    canonicalForm ((fderiv ℝ normalShearInv z) u) ((fderiv ℝ normalShearInv z) v) =
      canonicalForm u v := by
  rw [(hasFDerivAt_normalShearInv hz).fderiv]
  apply shearDerivative_preserves
  change -((fderiv ℝ angleMap z.2) (0, 1)).1 = -((fderiv ℝ angleMap z.2) (1, 0)).2
  rw [fderiv_angleMap_cross hz]

end
end JainFirst.Pairwise.TrineAngles
