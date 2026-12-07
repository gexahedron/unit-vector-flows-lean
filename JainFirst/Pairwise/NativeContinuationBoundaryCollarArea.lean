module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollar
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# The area of the same full-product continuation collar

The area density uses the actual native product two-form and actual manifold
derivatives of the constructed collar. The compact factors have zero derivative
in the collar direction, so the complete density is exactly the already proved
planar density. This gives the endpoint/cutoff formula and a neck-independent
bound without any bound on the variation of the original strip boundary.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The area density in the original full ambient form. -/
def fullAreaDensity (form : SmoothTwoForm I N)
    (F : ℝ × ℝ → CobordismFixedBoundaryAmbient N) (z : ℝ × ℝ) : ℝ :=
  (nativeLiftedCollarForm.prod form).eval₂ (F z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) F z (1, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) F z (0, 1))

/-- The full-product collar area on a finite parameter rectangle. -/
def fullArea (form : SmoothTwoForm I N) (σ₀ σ₁ clock : ℝ → ℝ)
    (boundary : ℝ → CobordismFixedBoundaryAmbient N) (a b : ℝ) : ℝ :=
  ∫ s in a..b, ∫ t in (0 : ℝ)..1,
    fullAreaDensity form (collar σ₀ σ₁ clock boundary) (s, t)

/-- The actual complex symplectic form is the determinant area density in
the literal real coordinate pair. -/
theorem complex_areaDensity {p : ℝ × ℝ → ℂ} {z : ℝ × ℝ}
    (hp : DifferentiableAt ℝ p z) :
    stdComplexSymplecticForm (fderiv ℝ p z (1, 0)) (fderiv ℝ p z (0, 1)) =
      PlanarGraphContinuation.areaDensity
        (fun q ↦ Complex.equivRealProdCLM (p q)) z := by
  have hd :
      fderiv ℝ (fun q ↦ Complex.equivRealProdCLM (p q)) z =
        Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ p z) := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      (Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp z
        hp.hasFDerivAt).fderiv
  simp only [PlanarGraphContinuation.areaDensity, hd,
    stdComplexSymplecticForm_apply, ContinuousLinearMap.comp_apply]; rfl

omit [IsManifold I ∞ N] in
/-- Every sphere coordinate is constant in the collar direction. This is
proved for the actual manifold derivative, not imposed as area data. -/
theorem collar_compact_derivative_zero
    (σ₀ σ₁ clock : ℝ → ℝ)
    (boundary : ℝ → CobordismFixedBoundaryAmbient N) (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡 2))
        (fun q ↦ (collar σ₀ σ₁ clock boundary q).1.2) z (0, 1) = 0 ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) I
        (fun q ↦ (collar σ₀ σ₁ clock boundary q).2) z (0, 1) = 0 := by
  constructor
  · have hd := TauCeti.mfderiv_comp_fst
      (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (I'' := ((𝓡 2).prod (𝓡 2)))
      (fun s : ℝ ↦ (boundary s).1.2) z
    have hv : mfderiv ((𝓘(ℝ)).prod (𝓘(ℝ))) ((𝓡 2).prod (𝓡 2))
        ((fun s : ℝ ↦ (boundary s).1.2) ∘ Prod.fst) z (0, 1) = 0 := by
      calc
        _ = mfderiv 𝓘(ℝ) ((𝓡 2).prod (𝓡 2))
            (fun s : ℝ ↦ (boundary s).1.2) z.1 0 :=
          congrArg (fun L :
            TangentSpace ((𝓘(ℝ)).prod (𝓘(ℝ))) z →L[ℝ]
              TangentSpace ((𝓡 2).prod (𝓡 2)) ((boundary z.1).1.2) ↦
                L (0, 1)) hd
        _ = 0 := map_zero _
    simpa +instances only [collar, Function.comp_def, ← modelWithCornersSelf_prod,
      chartedSpaceSelf_prod] using hv
  · have hd := TauCeti.mfderiv_comp_fst
      (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (I'' := I)
      (fun s : ℝ ↦ (boundary s).2) z
    have hv : mfderiv ((𝓘(ℝ)).prod (𝓘(ℝ))) I
        ((fun s : ℝ ↦ (boundary s).2) ∘ Prod.fst) z (0, 1) = 0 := by
      calc
        _ = mfderiv 𝓘(ℝ) I (fun s : ℝ ↦ (boundary s).2) z.1 0 :=
          congrArg (fun L :
            TangentSpace ((𝓘(ℝ)).prod (𝓘(ℝ))) z →L[ℝ]
              TangentSpace I ((boundary z.1).2) ↦ L (0, 1)) hd
        _ = 0 := map_zero _
    simpa +instances only [collar, Function.comp_def, ← modelWithCornersSelf_prod,
      chartedSpaceSelf_prod] using hv

/-- Full native area is exactly planar area. No compact-factor area or
unproved symplectic coordinate identification is supplied as a premise. -/
theorem fullAreaDensity_eq_planar (form : SmoothTwoForm I N)
    {σ₀ σ₁ clock : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ σ₀) (h₁ : ContDiff ℝ ∞ σ₁)
    (hc : ContDiff ℝ ∞ clock)
    {boundary : ℝ → CobordismFixedBoundaryAmbient N}
    (hb : ContMDiff 𝓘(ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ boundary) (z : ℝ × ℝ) :
    fullAreaDensity form (collar σ₀ σ₁ clock boundary) z =
      PlanarGraphContinuation.areaDensity
        (PlanarGraphContinuation.collar σ₀ σ₁ clock
          (fun s ↦ (boundary s).1.1.re)) z := by
  let F := collar σ₀ σ₁ clock boundary
  let p : ℝ × ℝ → ℂ := fun q ↦ (F q).1.1
  let q : ℝ × ℝ → UnitSphere × UnitSphere := fun w ↦ (F w).1.2
  let r : ℝ × ℝ → N := fun w ↦ (F w).2
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ F :=
    contMDiff_collar h₀ h₁ hc hb
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) p z :=
    (contMDiff_fst.comp (contMDiff_fst.comp hF)).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡 2)) q z :=
    (contMDiff_snd.comp (contMDiff_fst.comp hF)).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I r z :=
    (contMDiff_snd.comp hF).mdifferentiableAt (by simp)
  have hd (v : ℝ × ℝ) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) F z v =
        ((fderiv ℝ p z v, mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡 2)) q z v),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I r z v) := by
    change mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) (fun w ↦ ((p w, q w), r w)) z v = _
    rw [mfderiv_prodMk (hp.prodMk hq) hr, mfderiv_prodMk hp hq,
      mfderiv_eq_fderiv]
    rfl
  obtain ⟨hq0, hr0⟩ := collar_compact_derivative_zero (I := I) σ₀ σ₁ clock boundary z
  have heq : (fun w ↦ Complex.equivRealProdCLM (p w)) =
      PlanarGraphContinuation.collar σ₀ σ₁ clock
        (fun s ↦ (boundary s).1.1.re) := by
    funext w
    exact collar_planar_real σ₀ σ₁ clock boundary w
  have hp' : DifferentiableAt ℝ p z := mdifferentiableAt_iff_differentiableAt.mp hp
  change fullAreaDensity form F z = _
  rw [fullAreaDensity, hd, hd]
  rw [SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  change stdComplexSymplecticForm.constSmooth.eval₂ (p z)
      (fderiv ℝ p z (1, 0)) (fderiv ℝ p z (0, 1)) +
      (sphereAreaForm.prod sphereAreaForm).eval₂ (q z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡 2)) q z (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡 2)) q z (0, 1)) +
      form.eval₂ (r z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I r z (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I r z (0, 1)) = _
  rw [hq0, hr0, SmoothBundleForm.eval₂_zero_right,
    SmoothBundleForm.eval₂_zero_right, add_zero, add_zero,
    SymplecticForm.constSmooth_apply, complex_areaDensity hp', heq]

/-- Equality of the actual integrated full-product collar and the
previously constructed planar collar, on every finite cut. -/
theorem fullArea_eq_planar (form : SmoothTwoForm I N)
    {σ₀ σ₁ clock : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ σ₀) (h₁ : ContDiff ℝ ∞ σ₁)
    (hc : ContDiff ℝ ∞ clock)
    {boundary : ℝ → CobordismFixedBoundaryAmbient N}
    (hb : ContMDiff 𝓘(ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ boundary) (a b : ℝ) :
    fullArea form σ₀ σ₁ clock boundary a b =
      PlanarGraphContinuation.collarArea σ₀ σ₁ clock
        (fun s ↦ (boundary s).1.1.re) a b := by
  simp only [fullArea, fullAreaDensity_eq_planar form h₀ h₁ hc hb,
    PlanarGraphContinuation.collarArea]

/-- The complete native collar has the literal endpoint term minus the
cutoff correction from the manuscript. -/
theorem fullArea_eq_endpoint_correction (form : SmoothTwoForm I N)
    {σ₀ σ₁ clock : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ σ₀) (h₁ : ContDiff ℝ ∞ σ₁)
    (hc : ContDiff ℝ ∞ clock)
    {boundary : ℝ → CobordismFixedBoundaryAmbient N}
    (hb : ContMDiff 𝓘(ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ boundary) (a b : ℝ) :
    fullArea form σ₀ σ₁ clock boundary a b =
      clock b * PlanarGraphContinuation.primitive σ₀ σ₁ (boundary b).1.1.re -
        clock a * PlanarGraphContinuation.primitive σ₀ σ₁ (boundary a).1.1.re -
        PlanarGraphContinuation.correction σ₀ σ₁ clock
          (fun s ↦ (boundary s).1.1.re) a b := by
  have hx : ContDiff ℝ 1 (fun s ↦ (boundary s).1.1.re) :=
    (Complex.reCLM.contDiff.comp
      (contMDiff_iff_contDiff.mp (contMDiff_fst.comp (contMDiff_fst.comp hb)))).of_le
        (by simp)
  rw [fullArea_eq_planar form h₀ h₁ hc hb]
  exact PlanarGraphContinuation.collarArea_eq
    (h₀.of_le (by simp)) (h₁.of_le (by simp)) (hc.of_le (by simp)) hx a b

/-- The equality applies directly to the constructed band of the original
native continuation solution and its original physical lower boundary. -/
theorem physicalCollar_areaDensity (form : SmoothTwoForm I N)
    {D : ContinuationData (nativeLiftedCollarForm.prod form)}
    {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient N)}
    {input output : C(ChordInterval, CobordismFixedBoundaryAmbient N)}
    (u : ContinuationStrip D lower upper input output)
    {σ₀ σ₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ σ₀) (h₁ : ContDiff ℝ ∞ σ₁)
    {clock : ChordInterval → ℝ}
    (hc : ContDiff ℝ ∞ (fun s ↦ clock (stripParameter s))) (z : ℝ × ℝ) :
    fullAreaDensity form (physicalCollar σ₀ σ₁ clock u) z =
      PlanarGraphContinuation.areaDensity
        (PlanarGraphContinuation.collar σ₀ σ₁ (fun s ↦ clock (stripParameter s))
          (fun s ↦ (stripMap u.map (s, 0)).1.1.re)) z :=
  fullAreaDensity_eq_planar form h₀ h₁ hc (contMDiff_nativeLowerBoundary u) z

/-- One allowance works on every finite cut and every neck length for the
same full-product collar, with the original compact boundary unrestricted. -/
theorem exists_uniform_fullArea_bound (form : SmoothTwoForm I N)
    {σ₀ σ₁ η : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ σ₀) (h₁ : ContDiff ℝ ∞ σ₁)
    (hη : ContDiff ℝ ∞ η) (hmono : Monotone η)
    (hrange : ∀ s, η s ∈ Icc (0 : ℝ) 1) (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ T ≥ 0,
      ∀ {boundary : ℝ → CobordismFixedBoundaryAmbient N},
      ContMDiff 𝓘(ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ boundary →
      ∀ {a b : ℝ}, a ≤ b →
      (∀ s ∈ Icc a b, (boundary s).1.1.re ∈ Icc (-R) R) →
      |fullArea form σ₀ σ₁ (PlanarGraphContinuation.roundTrip η T) boundary a b| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := PlanarGraphContinuation.exists_uniform_roundTrip_collar_bound
    (h₀.of_le (by simp)) (h₁.of_le (by simp)) (hη.of_le (by simp)) hmono hrange R
  refine ⟨B, hB, fun T hT boundary hb a b hab hwindow ↦ ?_⟩
  have hc : ContDiff ℝ ∞ (PlanarGraphContinuation.roundTrip η T) :=
    (hη.comp (contDiff_id.add contDiff_const)).sub
      (hη.comp (contDiff_id.sub contDiff_const))
  have hx : ContDiff ℝ 1 (fun s ↦ (boundary s).1.1.re) :=
    (Complex.reCLM.contDiff.comp
      (contMDiff_iff_contDiff.mp (contMDiff_fst.comp (contMDiff_fst.comp hb)))).of_le
        (by simp)
  rw [fullArea_eq_planar form h₀ h₁ hc hb]
  exact hbound T hT hx hab hwindow

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
