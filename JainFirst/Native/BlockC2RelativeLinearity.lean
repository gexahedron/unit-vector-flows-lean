module

public import JainFirst.Native.BlockC2RelativeNaturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import all JainFirst.J0TriangleSphereArea
import all JainFirst.RelativeArea

/-!
# Additivity of actual relative integration in the differential form

This supplies the form-additivity step in the lower block's factorwise area
normalization. Each form is actually closed and vanishes on the embedded
boundary. The proof uses a smooth chain lifting the same integral relative
class on both sides.
-/

public noncomputable section

open CategoryTheory HomologicalComplex TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E H F K L M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace L] [ChartedSpace H L] [T2Space L] [SigmaCompactSpace L]
  [TopologicalSpace M] [ChartedSpace K M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ L] [IsManifold J ∞ M]

/-- Relative integration is additive in actual closed forms vanishing on the boundary. -/
theorem relativeArea_add {i : L → M} (hi : ContMDiff I J ∞ i)
    (he : Topology.IsEmbedding i) (φ ψ : SmoothForm J M ℝ 2)
    (hφ : mextDeriv φ.val = 0) (hψ : mextDeriv ψ.val = 0)
    (hvanφ : mpullback I J i φ.val = 0) (hvanψ : mpullback I J i ψ.val = 0)
    (B : ↥((TopPair.of (TopCat.ofHom ⟨i, hi.continuous⟩) he).singularHomology Zₘ 2)) :
    relativeArea hi he (φ + ψ)
        ((SmoothForm.isClosed_def _).mp
          (((SmoothForm.isClosed_def _).mpr hφ).add ((SmoothForm.isClosed_def _).mpr hψ)))
        (by rw [SmoothForm.add_toRoughForm, mpullback_add, hvanφ, hvanψ, add_zero]) B =
      relativeArea hi he φ hφ hvanφ B + relativeArea hi he ψ hψ hvanψ B := by
  let P := smoothRelativePair hi he
  let R := P.chainComplex Zₘ
  let e := smoothRelativeHomologyIso hi he (n := 2)
  obtain ⟨x, hx⟩ := R.moduleCat_homologyπ_surjective 2 (e.inv B)
  have hex := (shortExact_iff_degreewise_shortExact _).mp
    (P.shortExact_chainComplexShortComplex Zₘ)
  have hsur : Function.Surjective
      ((P.chainComplexπ Zₘ).f 2 : (P.right.chainComplex Zₘ).X 2 → R.X 2) :=
    (hex 2).moduleCat_surjective_g
  obtain ⟨c, hc⟩ := hsur (R.iCycles 2 x)
  have hB : e.hom (R.homologyπ 2 x) = B := by
    rw [hx]
    exact ConcreteCategory.congr_hom e.inv_hom_id B
  rw [← hB,
    relativeArea_apply_of_smooth_lift hi he (φ + ψ) _ _ x c hc.symm,
    relativeArea_apply_of_smooth_lift hi he φ hφ hvanφ x c hc.symm,
    relativeArea_apply_of_smooth_lift hi he ψ hψ hvanψ x c hc.symm,
    SmoothForm.add_toRoughForm]
  exact JainFirst.SphereAreaComparison.integration_add _ _
    (φ.isSmoothForm.of_le (by simp)) (ψ.isSmoothForm.of_le (by simp)) c

end JainFirst.Native.Slice.Block
