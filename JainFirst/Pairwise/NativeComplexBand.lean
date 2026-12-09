module

public import JainFirst.Pairwise.NativeCircleCollarFamily

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false

/-- One actual injective longitude chart inside the nonpolar complex band. -/
def complexLongitudeDomain : Opens complexLiftDomain :=
  ⟨{z | |(z.val.2).re| < Real.pi / 2},
    isOpen_lt ((Complex.continuous_re.comp continuous_subtype_val.snd).abs) continuous_const⟩

/-- Height and longitude before exponentiation, with their actual ranges. -/
def complexLongitudeCoordinates (z : complexLongitudeDomain) :
    ℂ × (Height × Ioo (0 : ℝ) (2 * Real.pi)) :=
  (z.val.val.1, (complexLiftHeight z.val,
    ⟨Real.pi + 2 * z.val.val.2.re, by
      have hz : |z.val.val.2.re| < Real.pi / 2 := z.property
      have h := abs_lt.mp hz
      constructor <;> linarith⟩))

theorem continuous_complexLongitudeCoordinates : Continuous complexLongitudeCoordinates := by
  have hv : Continuous (fun z : complexLongitudeDomain => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact hv.fst.prodMk
    (((Complex.continuous_im.comp hv.snd).div_const 2).subtype_mk _ |>.prodMk
      ((continuous_const.add (continuous_const.mul
        (Complex.continuous_re.comp hv.snd))).subtype_mk _))

theorem complexLongitudeCoordinates_isEmbedding : IsEmbedding complexLongitudeCoordinates := by
  let recover : ℂ × (Height × Ioo (0 : ℝ) (2 * Real.pi)) → ℂ × ℂ := fun z =>
    (z.1, ((((z.2.2 : ℝ) - Real.pi) / 2 : ℝ) : ℂ) +
      ((2 * (z.2.1 : ℝ) : ℝ) : ℂ) * Complex.I)
  have hr : Continuous recover := by dsimp [recover]; fun_prop
  have he : recover ∘ complexLongitudeCoordinates =
      (Subtype.val : complexLiftDomain → ℂ × ℂ) ∘
        (Subtype.val : complexLongitudeDomain → complexLiftDomain) := by
    funext z
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> simp [recover, complexLongitudeCoordinates, complexLiftHeight]
      ring
  apply IsEmbedding.of_comp continuous_complexLongitudeCoordinates hr
  rw [he]
  exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

/-- The actual reduced map in the planar line and circular annulus. -/
def complexLongitudeReduced (z : complexLongitudeDomain) : ℂ × Base :=
  ((complexLongitudeCoordinates z).1,
    ((complexLongitudeCoordinates z).2.1, Circle.exp (complexLongitudeCoordinates z).2.2))

theorem complexLongitudeReduced_isEmbedding : IsEmbedding complexLongitudeReduced :=
  (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap
    circleExp_interval_isOpenEmbedding.isEmbedding)).comp complexLongitudeCoordinates_isEmbedding

/-- The genuine circular lift on this full longitude chart. -/
def nativeComplexBandLift (p : complexLongitudeDomain × Circle) :
    ℂ × (UnitSphere × UnitSphere) := complexCircleLift (p.1.val,p.2)

/-- This actual five-dimensional chart map is embedded. The assertion includes
the true circular fibre and uses the explicit longitude inverse. -/
theorem nativeComplexBandLift_isEmbedding : IsEmbedding nativeComplexBandLift :=
  (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp
    ((IsEmbedding.id.prodMap bundleHomeomorph.isEmbedding).comp
      ((Homeomorph.prodAssoc ℂ Base Circle).isEmbedding.comp
        (complexLongitudeReduced_isEmbedding.prodMap IsEmbedding.id)))

theorem contMDiff_nativeComplexBandLift :
    ContMDiff (𝓘(ℝ, ℂ × ℂ).prod (𝓡 1))
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞ nativeComplexBandLift :=
  contMDiff_complexCircleLift.comp
    ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd)

end JainFirst.Pairwise.GraphTrace
