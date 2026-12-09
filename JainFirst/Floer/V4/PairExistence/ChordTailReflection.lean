module

public import JainFirst.StripEndscEnergy
import all JainFirst.StripEndsc

/-!
# The negative end of the strip area estimate

Reversing both source coordinates preserves the ordered symplectic area and
interchanges the trace planes. The change of variable also identifies the
restricted original and reversed tail integrals.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff RealInnerProductSpace

namespace JainFirst.Floer.V4

local notation "T" => Icc (0 : ℝ) 1
local notation "R" => JainFirst.reverseStrip

private theorem reverseStrip_preimage_negativeTail (a : ℝ) :
    R ⁻¹' (Iic a ×ˢ T) = Ici (-a) ×ˢ T := by
  ext ⟨s, t⟩
  rw [mem_preimage, reverseStrip_apply]
  change (-s ≤ a ∧ 0 ≤ 1 - t ∧ 1 - t ≤ 1) ↔ -a ≤ s ∧ 0 ≤ t ∧ t ≤ 1
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem measurePreserving_reverseStrip : MeasurePreserving R volume volume := by
  rw [Measure.volume_eq_prod]
  have hcoord (b : ℝ) : MeasurePreserving (fun s : ℝ ↦ b - s) volume volume := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume b).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact (hcoord 0).prod (hcoord 1)

private theorem measurableEmbedding_reverseStrip : MeasurableEmbedding R := by
  have h : MeasurableEmbedding (fun z : ℝ × ℝ ↦ (0, 1) + -z) :=
    (Homeomorph.addLeft ((0, 1) : ℝ × ℝ)).toMeasurableEquiv.measurableEmbedding.comp
      (Homeomorph.neg (ℝ × ℝ)).toMeasurableEquiv.measurableEmbedding
  rw [show R = _ from funext (fun z ↦ sub_eq_add_neg (0, 1) z)]
  exact h

private theorem measurePreserving_reverseStrip_negativeTail (a : ℝ) :
    MeasurePreserving R (volume.restrict (Ici (-a) ×ˢ T)) (volume.restrict (Iic a ×ˢ T)) := by
  have h := measurePreserving_reverseStrip.restrict_preimage_emb
    measurableEmbedding_reverseStrip (Iic a ×ˢ T)
  rwa [reverseStrip_preimage_negativeTail] at h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Reflected slice-action estimate on an actual closed negative tail. -/
theorem stripEnd_negativeAreaTail_le_exp_of_coercive
    {σ : SymplecticForm V} {J₀ : V →L[ℝ] V} {L₀ L₁ : Submodule ℝ V}
    {u : ℝ × ℝ → V} {a c γ : ℝ} (hc : 0 < c)
    (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖) (hσ : ∀ v w, σ v w = -⟪v, J₀ w⟫)
    (hgap : IsStripSpectralGap J₀ L₁ L₀ γ)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu : ContDiffOn ℝ 2 u (Iic a ×ˢ T))
    (hu₀ : ∀ s ≤ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≤ a, u (s, 1) ∈ L₁)
    {e : ℝ × ℝ → ℝ} (he : IntegrableOn e (Iic a ×ˢ T))
    (harea : ∀ z ∈ Iic a ×ˢ T, e z =
      σ (fderivWithin ℝ u (Iic a ×ˢ T) z (1, 0)) (fderivWithin ℝ u (Iic a ×ˢ T) z (0, 1)))
    (hcoercive : ∀ z ∈ Iic a ×ˢ T, c * ‖fderivWithin ℝ u (Iic a ×ˢ T) z (0, 1)‖ ^ 2 ≤ e z) :
    ∀ s ≤ a, (∫ z in Iic s ×ˢ T, e z) ≤ (∫ z in Iic a ×ˢ T, e z) *
      Real.exp (-(2 * (c * γ)) * (a - s)) := by
  let Q := Iic a ×ˢ T
  let Qr := Ici (-a) ×ˢ T
  let v := u ∘ R
  let er := e ∘ R
  have hR : MapsTo R Qr Q := fun z hz ↦ (show z ∈ R ⁻¹' Q by
    rw [show Q = Iic a ×ˢ T from rfl, reverseStrip_preimage_negativeTail]; exact hz)
  have hRs : ContDiff ℝ 2 R := contDiff_const.sub contDiff_id
  have hv : ContDiffOn ℝ 2 v Qr := hu.comp hRs.contDiffOn hR
  have hDv (z : ℝ × ℝ) (hz : z ∈ Qr) (w : ℝ × ℝ) :
      fderivWithin ℝ v Qr z w = -fderivWithin ℝ u Q (R z) w := by
    have hd := ((hu.differentiableOn (by norm_num) (R z) (hR hz)).hasFDerivWithinAt.comp z
      ((reverseStrip_hasFDerivAt z).hasFDerivWithinAt) hR).fderivWithin
      (((uniqueDiffOn_Ici (-a)).prod (uniqueDiffOn_Icc zero_lt_one)) z hz)
    refine (DFunLike.congr_fun hd w).trans ?_
    change fderivWithin ℝ u Q (R z) (-w) = -fderivWithin ℝ u Q (R z) w
    exact map_neg _ _
  have hv₀ (s : ℝ) (hs : -a ≤ s) : v (s, 0) ∈ L₁ := by
    simpa [v, reverseStrip_apply] using hu₁ (-s) (by linarith)
  have hv₁ (s : ℝ) (hs : -a ≤ s) : v (s, 1) ∈ L₀ := by
    simpa [v, reverseStrip_apply] using hu₀ (-s) (by linarith)
  have her : IntegrableOn er Qr :=
    ((measurePreserving_reverseStrip_negativeTail a).integrable_comp_emb
      measurableEmbedding_reverseStrip).2 he
  have hvarea (z : ℝ × ℝ) (hz : z ∈ Qr) : er z =
      σ (fderivWithin ℝ v Qr z (1, 0)) (fderivWithin ℝ v Qr z (0, 1)) := by
    rw [hDv z hz, hDv z hz]
    let F := σ.toBilinForm
    let x := fderivWithin ℝ u Q (R z) (1, 0)
    let y := fderivWithin ℝ u Q (R z) (0, 1)
    change e (R z) = F (-x) (-y)
    calc
      _ = F x y := harea _ (hR hz)
      _ = F (-x) (-y) := by
        rw [map_neg F x, show (-F x) (-y) = -(F x) (-y) from rfl,
          map_neg, neg_neg]
  have hvcoe (z : ℝ × ℝ) (hz : z ∈ Qr) :
      c * ‖fderivWithin ℝ v Qr z (0, 1)‖ ^ 2 ≤ er z := by
    rw [hDv z hz, norm_neg]
    exact hcoercive _ (hR hz)
  have hb := stripEnd_areaTail_le_exp_of_coercive hc hJ₀ hσ hgap hL₁ hL₀
    hv hv₀ hv₁ her hvarea hvcoe
  have hint (s : ℝ) : (∫ z in Ici (-s) ×ˢ T, er z) = ∫ z in Iic s ×ˢ T, e z :=
    (measurePreserving_reverseStrip_negativeTail s).integral_comp measurableEmbedding_reverseStrip e
  intro s hs
  have h := hb (-s) (by linarith)
  rw [hint s, hint a, show -s - -a = a - s by ring] at h
  exact h

end JainFirst.Floer.V4
