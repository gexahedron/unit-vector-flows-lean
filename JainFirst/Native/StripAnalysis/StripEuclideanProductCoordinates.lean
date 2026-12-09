module

public import JainFirst.Native.StripAnalysis.StripRealProductGauge
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace

/-! The Euclidean and finite-product norms have the same exact complex trace coordinates. -/

public noncomputable section

open Complex Function Matrix Set TauCeti WithLp

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "Vec" n:max => ((Fin n → ℂ))
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)

/-- The identical pointwise coordinates, read in the product norm. -/
abbrev stripEuclideanProductEquiv (n : ℕ) : H n ≃L[ℝ] Vec n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)

/-- The standard compatible constant structure on the complex Euclidean fibre. -/
abbrev stripEuclideanPrincipal (n : ℕ) : H n →L[ℝ] H n :=
  (AlmostComplexStructure.ofComplexModule (H n)).toLinearMap.toContinuousLinearMap

theorem stripEuclideanProductEquiv_intertwines (n : ℕ) (v : H n) :
    stripEuclideanProductEquiv n (stripEuclideanPrincipal n v) =
      scalarStripDiagonalPrincipal (stripEuclideanProductEquiv n v) := by
  have h : stripEuclideanPrincipal n v = Complex.I • v := by
    change (AlmostComplexStructure.ofComplexModule (H n)) v = _
    exact AlmostComplexStructure.ofComplexModule_apply v
  rw [h, scalarStripDiagonalPrincipal_apply]
  rfl

/-- The same real-image plane is retained by passing from the Euclidean norm
to the product coordinate norm. -/
theorem stripEuclideanProductEquiv_map_realImage {n : ℕ} (M : Mat n) :
    M.realImage.map (stripEuclideanProductEquiv n).toLinearMap =
      (stripRealProduct n).map (stripMatrixOperator M).toLinearMap := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_realImage_iff_exists_mulVec.mp hw
    exact ⟨fun i ↦ (a i : ℂ), mem_stripRealProduct.mpr fun _ ↦ Complex.ofReal_im _,
      stripMatrixOperator_apply _ _⟩
  · rintro ⟨w, hw, rfl⟩
    let a (i : Fin n) := (w i).re
    have ha : (fun i ↦ (a i : ℂ)) = w := by
      funext i
      exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, mem_stripRealProduct.mp hw i])
    refine ⟨toLp 2 (M *ᵥ w), Matrix.mem_realImage_iff_exists_mulVec.mpr ?_, ?_⟩
    · exact ⟨a, by rw [ha]⟩
    · rw [show (stripEuclideanProductEquiv n).toLinearMap (toLp 2 (M *ᵥ w)) = M *ᵥ w from rfl]
      exact (stripMatrixOperator_apply _ _).symm

end JainFirst.Native.StripAnalysis

