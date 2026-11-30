module

public import JainFirst.Floer.StableMarkedRigidity
public import JainFirst.Floer.PolygonDataTransport
public import JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.StableNormalization

/-!
# Families of inverse normalizers and derivatives

The inverse normalizer is the reverse triangle gauge on the closed disc by
three-mark rigidity. The forward normalizer's partial derivative is smooth
also at source points on the disc boundary.
-/

public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer

private theorem triangleNormalizer_inv_eqOn_reverseGauge (q : PolygonDomain 2) :
    EqOn (triangleNormalizer q).invFun (triangleGauge normalizedTriangle q).toFun closedDisc := by
  let a := triangleNormalizer q
  let b := triangleGauge normalizedTriangle q
  let f := b.trans a
  have hf (i : Fin 3) : f.toFun (normalizedTriangle.puncture i) = normalizedTriangle.puncture i := by
    change a.toFun (b.toFun (normalizedTriangle.puncture i)) = normalizedTriangle.puncture i
    rw [show b.toFun (normalizedTriangle.puncture i) = q.puncture i from triangleGauge_puncture _ _ i]
    exact triangleNormalizer_puncture q i
  have hid := f.eqOn_id_of_fixed_triangle normalizedTriangle hf
  intro z hz
  have he := hid hz
  change a.toFun (b.toFun z) = z at he
  have hinv := congrArg a.invFun he
  rw [a.inverse.1 (b.mapsTo_closed hz)] at hinv
  exact hinv.symm

/-- The inverse stable normalizer varies smoothly on the full closed disc. -/
theorem stableNormalizer_inv_contDiffOn {m n : ℕ} (hn : 2 ≤ n)
    {d : (Fin m → ℝ) → Domain n} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℂ ↦ (stableNormalizer hn (d p.1)).invFun p.2)
      (U ×ˢ closedDisc) := by
  have hframe : ContDiffOn ℝ ∞ (fun a ↦ (frameTriangle hn (d a)).angle) U := by
    apply contDiffOn_pi.mpr
    intro i
    exact (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) (frameIndex hn i)).comp_contDiffOn hd
  have h := triangleGauge_contDiffOn
    (d := fun _ : Fin m → ℝ ↦ normalizedTriangle) (e := fun a ↦ frameTriangle hn (d a))
    (contDiffOn_const (c := normalizedTriangle.angle)) hframe
  refine h.congr ?_
  intro p hp
  exact triangleNormalizer_inv_eqOn_reverseGauge (frameTriangle hn (d p.1)) hp.2

/-- The source derivative of the stable normalizer varies smoothly up to the boundary. -/
theorem stableNormalizer_fderivWithin_contDiffOn {m n : ℕ} (hn : 2 ≤ n)
    {d : (Fin m → ℝ) → Domain n} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℂ ↦
      fderivWithin ℝ (stableNormalizer hn (d p.1)).toFun closedDisc p.2) (U ×ˢ closedDisc) := by
  let A := Fin m → ℝ
  let S : Set (A × ℂ) := U ×ˢ closedDisc
  let F : (A × ℂ) → ℂ → ℂ := fun p ↦ (stableNormalizer hn (d p.1)).toFun
  let pr : (A × ℂ) × ℂ → A × ℂ := fun q ↦ (q.1.1, q.2)
  have h₁ : ContDiff ℝ ∞ (Prod.fst : A × ℂ → A) := contDiff_fst
  have h₂ : ContDiff ℝ ∞ (Prod.fst : (A × ℂ) × ℂ → A × ℂ) := contDiff_fst
  have h₃ : ContDiff ℝ ∞ (Prod.snd : (A × ℂ) × ℂ → ℂ) := contDiff_snd
  have hpr : ContDiff ℝ ∞ pr := (h₁.comp h₂).prodMk h₃
  have hmaps : MapsTo pr (S ×ˢ closedDisc) S := fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  intro p hp
  let G : A × ℂ → ℂ := fun q ↦ F q q.2
  have hG : ContDiffWithinAt ℝ ∞ G S p := stableNormalizer_contDiffOn hn hd p hp
  have hF : ContDiffWithinAt ℝ ∞ F.uncurry (S ×ˢ closedDisc) (p, p.2) :=
    ContDiffWithinAt.comp (p, p.2) (g := G) (f := pr) hG hpr.contDiffWithinAt hmaps
  exact ContDiffWithinAt.fderivWithin (f := F) (g := Prod.snd) hF contDiffWithinAt_snd
    DiscAutomorphism.uniqueDiffOn_closedDisc (by simp) hp (fun _ hq ↦ hq.2)

end JainFirst.NativeInterface.V2
