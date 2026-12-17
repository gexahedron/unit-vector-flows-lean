module

public import JainFirst.Unconditional.CylindricalEndData.Boundary.Interfaces
public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian

/-!
# Item 1: the actual outgoing map as a smooth diffeomorphism

The selected sphere-end homeomorphism `nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)` is, as a map,
the existing diffeomorphism `nativeSphereEndDiffeomorph` (rotation flow at time `1`, then shear flow at time `-1`;
`nativeSphereEndDiffeomorph_eq_actual`). Its inverse is therefore the inverse of that diffeomorphism (the two Hamiltonian
flows at the opposite times), hence smooth. The explicit inverse `nativeTraceEdgeEndHomeomorphInv` of the actual
outgoing map acts by this inverse on the two darts of the selected edge and fixes every other dart, so it is smooth
(`contMDiff_nativeTraceEdgeEndHomeomorphInv`). Bundling: `nativeTraceEdgeEndDiffeomorph`, whose homeomorphism is
literally `nativeTraceEdgeEndHomeomorph` and whose map is literally `nativeTraceEdgeEndMap`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Boundary

open JainFirst.Floer JainFirst.Pairwise JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The inverse of the selected sphere-end homeomorphism is the inverse of the existing diffeomorphism with the same
map. -/
theorem nativeSphereEndHomeomorph_symm_eq {R : ℝ} (Q : SphereEndShearData R) :
    ((nativeSphereEndHomeomorph Q).symm : N → N) = (nativeSphereEndDiffeomorph Q).symm := by
  funext y
  apply (nativeSphereEndHomeomorph Q).injective
  rw [Homeomorph.apply_symm_apply]
  have h := congrFun (nativeSphereEndDiffeomorph_eq_actual Q) ((nativeSphereEndDiffeomorph Q).symm y)
  exact (h.symm.trans ((nativeSphereEndDiffeomorph Q).apply_symm_apply y)).symm

/-- The inverse of the selected sphere-end homeomorphism is smooth. -/
theorem contMDiff_nativeSphereEndHomeomorph_symm {R : ℝ} (Q : SphereEndShearData R) :
    ContMDiff I₂ I₂ ∞ ((nativeSphereEndHomeomorph Q).symm : N → N) := by
  rw [nativeSphereEndHomeomorph_symm_eq]
  exact (nativeSphereEndDiffeomorph Q).symm.contMDiff

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)

/-- **Smoothness of the explicit inverse** of the actual outgoing map. -/
theorem contMDiff_nativeTraceEdgeEndHomeomorphInv {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    ContMDiff Iₛ Iₛ ∞ (nativeTraceEdgeEndHomeomorphInv hR hsmall e) := by
  apply contMDiff_pi_iff.2
  intro d
  by_cases hd : d.1 = e
  · have hPair : ContMDiff Iₛ I₂ ∞ (fun x : Mₛ ↦ (x (e, false), x (e, true))) :=
      contMDiff_apply.prodMk contMDiff_apply
    have hEnd : ContMDiff Iₛ I₂ ∞
        (fun x : Mₛ ↦ (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).symm
          (x (e, false), x (e, true))) := by
      simpa only [Function.comp_def] using
        (contMDiff_nativeSphereEndHomeomorph_symm (nativeTraceSphereEndData hR hsmall)).comp hPair
    cases hb : d.2
    · simpa only [nativeTraceEdgeEndHomeomorphInv, ite_eq_left hd, hb,
        Bool.false_eq_true, ite_false] using hEnd.fst
    · simpa only [nativeTraceEdgeEndHomeomorphInv, ite_eq_left hd, hb, ite_true] using hEnd.snd
  · simpa only [nativeTraceEdgeEndHomeomorphInv, ite_eq_right hd] using
      (contMDiff_apply : ContMDiff Iₛ (𝓡 2) ∞ (fun x : Mₛ ↦ x d))

/-- **The actual outgoing map as a smooth diffeomorphism** of the sphere product: the proved homeomorphism
`nativeTraceEdgeEndHomeomorph` with the smoothness of its map and of its explicit inverse. -/
def nativeTraceEdgeEndDiffeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ where
  toEquiv := (nativeTraceEdgeEndHomeomorph hR hsmall e).toEquiv
  contMDiff_toFun := contMDiff_nativeTraceEdgeEndMap hR hsmall e
  contMDiff_invFun := contMDiff_nativeTraceEdgeEndHomeomorphInv hR hsmall e

@[simp] theorem nativeTraceEdgeEndDiffeomorph_apply {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    (x : Mₛ) : nativeTraceEdgeEndDiffeomorph hR hsmall e x = nativeTraceEdgeEndMap hR hsmall e x := rfl

@[simp] theorem nativeTraceEdgeEndDiffeomorph_symm_apply {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (e : E) (x : Mₛ) :
    (nativeTraceEdgeEndDiffeomorph hR hsmall e).symm x = nativeTraceEdgeEndHomeomorphInv hR hsmall e x := rfl

/-- The map of the diffeomorphism is the actual retained outgoing map. -/
theorem coe_nativeTraceEdgeEndDiffeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    (nativeTraceEdgeEndDiffeomorph hR hsmall e : Mₛ → Mₛ) = nativeTraceEdgeEndMap hR hsmall e := rfl

/-- The homeomorphism of the diffeomorphism is the proved homeomorphism `nativeTraceEdgeEndHomeomorph`. -/
theorem nativeTraceEdgeEndDiffeomorph_toHomeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    (nativeTraceEdgeEndDiffeomorph hR hsmall e).toHomeomorph = nativeTraceEdgeEndHomeomorph hR hsmall e :=
  Homeomorph.ext fun _ ↦ rfl

/-- A diffeomorphism whose map is the actual outgoing map is `nativeTraceEdgeEndDiffeomorph`. -/
theorem eq_nativeTraceEdgeEndDiffeomorph {R : ℝ} {hR : 0 < R} {hsmall : R < 1 / 8} {e : E}
    {Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ} (hΦ : (Φ : Mₛ → Mₛ) = nativeTraceEdgeEndMap hR hsmall e) :
    Φ = nativeTraceEdgeEndDiffeomorph hR hsmall e :=
  Diffeomorph.ext fun x ↦ congrFun hΦ x

variable (E) in
/-- **Item 1 (inverse smoothness).** -/
theorem endMapInverseSmooth : EndMapInverseSmooth E :=
  fun hR hsmall e ↦ contMDiff_nativeTraceEdgeEndHomeomorphInv hR hsmall e

variable (E) in
/-- **Item 1 (bundling).** -/
theorem endMapDiffeomorph : EndMapDiffeomorph E :=
  fun hR hsmall e ↦ ⟨nativeTraceEdgeEndDiffeomorph hR hsmall e,
    nativeTraceEdgeEndDiffeomorph_toHomeomorph hR hsmall e⟩

end JainFirst.Unconditional.CylindricalEndData.Boundary
