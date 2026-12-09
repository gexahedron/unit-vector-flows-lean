module

public import JainFirst.NativeInterface.Sobolev
public import JainFirst.Floer.PolygonResidualFrame
public import JainFirst.DiscBoundaryExpansionEmbedding
public import JainFirst.Floer.PolygonCalculus

/-!
# The polygon residual in the cylindrical source frame

The target direction is the pushforward of the first raw jet direction under
the actual source transport. Its complex partner is formed on the transported
disc. This retains the physical equation on the core even when the source
transport is not conformal, and gives the literal strip directions on each end.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d e : Domain n}

/-- The differentials of two smooth inverse source transports are inverse on the
punctured closed surface, including every unpunctured boundary point. -/
theorem fderivWithin_polygonTransport_leftInverse {τ σ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface)
    (hInv : LeftInvOn σ τ d.surface) {w : ℂ} (hw : w ∈ d.surface) :
    (fderivWithin ℝ σ e.surface (τ w)).comp (fderivWithin ℝ τ d.surface w) =
      ContinuousLinearMap.id ℝ ℂ := by
  have huniq := d.uniqueDiffOn_surface w hw
  have hcomp := fderivWithin_comp w
    ((hσ _ (hMaps hw)).differentiableWithinAt (by simp))
    ((hτ w hw).differentiableWithinAt (by simp)) hMaps huniq
  have hId : EqOn (σ ∘ τ) id d.surface := hInv
  rw [fderivWithin_congr' hId hw, fderivWithin_id huniq] at hcomp
  exact hcomp.symm

theorem SobolevData.first_ne_zero_of_valid {S : SobolevData}
    (hS : S.Valid d) {w : ℂ} (hw : w ∈ d.surface) : S.first w ≠ 0 := by
  intro hz
  have hinj := (hS.2.2.2.2.2 w hw).2.2.2.injective
  have hEq : (1 : ℝ) • S.first w + (0 : ℝ) • S.second w =
      (0 : ℝ) • S.first w + (0 : ℝ) • S.second w := by simp [hz]
  have h := congrArg Prod.fst (hinj (a₁ := (1, 0)) (a₂ := (0, 0)) hEq)
  exact one_ne_zero h

/-- The transported first cylindrical jet direction, with the derivative taken within
the actual reference surface. -/
def polygonSourceDirection (S : SobolevData) (d : Domain n) (τ : ℂ → ℂ) (w : ℂ) : ℂ :=
  fderivWithin ℝ τ d.surface w (S.first w)

theorem polygonSourceDirection_ne_zero {S : SobolevData} (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hInv : LeftInvOn σ τ d.surface)
    {w : ℂ} (hw : w ∈ d.surface) : polygonSourceDirection S d τ w ≠ 0 := by
  intro hz
  have h := DFunLike.congr_fun
    (fderivWithin_polygonTransport_leftInverse hτ hσ hMaps hInv hw) (S.first w)
  change fderivWithin ℝ σ e.surface (τ w) (polygonSourceDirection S d τ w) = S.first w at h
  rw [hz, map_zero] at h
  exact S.first_ne_zero_of_valid hS hw h.symm

section Residual

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The true residual in the target direction obtained from the source completion. -/
def cylindricalPolygonResidual (S : SobolevData) (d : Domain n)
    (Q : Perturbation (form := form) e) (τ : ℂ → ℂ) (u : ℂ → M) (w : ℂ) :
    TangentSpace I (u (τ w)) :=
  Q.residualAlong u (τ w) (polygonSourceDirection S d τ w)

/-- Pullback of the completed representative does not change the native equation. -/
theorem cylindricalPolygonResidual_eq_zero_iff {S : SobolevData} (hS : S.Valid d)
    (Q : Perturbation (form := form) e) (u : ℂ → M)
    {τ σ : ℂ → ℂ} (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hInv : LeftInvOn σ τ d.surface)
    {w : ℂ} (hw : w ∈ d.surface) :
    cylindricalPolygonResidual S d Q τ u w = 0 ↔
      Q.derivative u (τ w) Complex.I = Q.complexStructure (τ w) (u (τ w)) (Q.derivative u (τ w) 1) :=
  Q.residualAlong_eq_zero_iff u (τ w) (polygonSourceDirection_ne_zero hS hτ hσ hMaps hInv hw)

/-- Vanishing on the pulled-back interior is equivalent to the actual polygon PDE on the disc. -/
theorem cylindricalPolygonResidual_eq_zero_iff_perturbedCR {S : SobolevData} (hS : S.Valid d)
    (Q : Perturbation (form := form) e) (u : ℂ → M)
    {τ σ : ℂ → ℂ} (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hBij : BijOn τ d.surface e.surface) (hInv : LeftInvOn σ τ d.surface) :
    (∀ w ∈ d.surface, τ w ∈ Floer.openDisc → cylindricalPolygonResidual S d Q τ u w = 0) ↔
      PerturbedCR Q u := by
  constructor
  · intro h z hz
    obtain ⟨w, hw, rfl⟩ := hBij.2.2 (DiscBoundaryExpansion.openDisc_subset_surface e hz)
    exact (cylindricalPolygonResidual_eq_zero_iff hS Q u hτ hσ hBij.1 hInv hw).1 (h w hw hz)
  · intro h w hw hz
    exact (cylindricalPolygonResidual_eq_zero_iff hS Q u hτ hσ hBij.1 hInv hw).2 (h _ hz)

/-- On an actual end where the transport intertwines the source charts, the
pushed direction is literally the destination end's longitudinal direction. -/
theorem polygonSourceDirection_end {S : SobolevData}
    (P : Perturbation (form := form) d) (Q : Perturbation (form := form) e)
    {δ : ℝ} (hC : CylindricalOnEnds P S δ) {τ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface)
    (i : Fin (n + 1)) {z : ℝ × ℝ}
    (hz : z ∈ interior (Floer.endHalfStrip (decide (i = 0))))
    (hTransport : τ ∘ (P.endChart i).toFun =ᶠ[𝓝 z] (Q.endChart i).toFun) :
    polygonSourceDirection S d τ ((P.endChart i).toFun z) =
      fderiv ℝ (Q.endChart i).toFun z (1, 0) := by
  have hop : (P.endChart i).toFun z ∈ Floer.openDisc :=
    (P.endChart i).mapsTo_interior _ hz
  have hmem : d.surface ∈ 𝓝 ((P.endChart i).toFun z) :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hop)
      (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hτdiff : DifferentiableAt ℝ τ ((P.endChart i).toFun z) :=
    ((hτ _ (DiscBoundaryExpansion.openDisc_subset_surface d hop)).differentiableWithinAt
      (by simp)).differentiableAt hmem
  have hEndDiff : DifferentiableAt ℝ (P.endChart i).toFun z :=
    (((P.endChart i).smooth _ (interior_subset hz)).differentiableWithinAt
      (by simp)).differentiableAt (mem_interior_iff_mem_nhds.1 hz)
  rw [polygonSourceDirection, (hC i z hz).1, fderivWithin_of_mem_nhds hmem,
    ← ContinuousLinearMap.comp_apply, ← fderiv_comp z hτdiff hEndDiff]
  exact DFunLike.congr_fun hTransport.fderiv_eq (1, 0)

/-- The cylindrical residual on a transported end uses the two actual strip directions,
with the destination perturbation evaluated at the corresponding point. -/
theorem cylindricalPolygonResidual_end {S : SobolevData}
    (P : Perturbation (form := form) d) (Q : Perturbation (form := form) e)
    {δ : ℝ} (hC : CylindricalOnEnds P S δ) {τ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (u : ℂ → M)
    (i : Fin (n + 1)) {z : ℝ × ℝ}
    (hz : z ∈ interior (Floer.endHalfStrip (decide (i = 0))))
    (hTransport : τ ∘ (P.endChart i).toFun =ᶠ[𝓝 z] (Q.endChart i).toFun) :
    cylindricalPolygonResidual S d Q τ u ((P.endChart i).toFun z) =
      Q.derivative u (τ ((P.endChart i).toFun z)) (fderiv ℝ (Q.endChart i).toFun z (0, 1)) -
        Q.complexStructure (τ ((P.endChart i).toFun z)) (u (τ ((P.endChart i).toFun z)))
          (Q.derivative u (τ ((P.endChart i).toFun z)) (fderiv ℝ (Q.endChart i).toFun z (1, 0))) := by
  rw [cylindricalPolygonResidual, polygonSourceDirection_end P Q hC hτ i hz hTransport,
    Floer.PolygonData.residualAlong, ← (Q.endChart i).conformal z hz]

end Residual

end JainFirst.NativeInterface
