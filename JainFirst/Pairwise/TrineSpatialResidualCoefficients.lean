module

public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual variable-structure trine chart coefficients

The true Gram left inverse reads the native coordinate of a physical
vertical tangent. Radial normalization extends the actual structure and
actual Hamiltonian vector field simultaneously in time and space. Both
are evaluated at the displaced tube point, not just at its centre.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "FeaturePoint" => (Features × Fibre)
local notation "JetPoint" => (Jets × Fibre)
local notation "TimeAmbient" => (ℝ × Ambient)
local notation "Uₐ" => (sphereProductAmbientOpen (Fin 3) : Set Ambient)
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)

/-- The extension is exactly the original time-varying trine complex structure
on physical tangents at all actual sphere tuples. -/
def trineSpatialAmbientComplex (D : StripData trineProductForm) : TimeAmbient → Ambient →L[ℝ] Ambient :=
  spatialAmbientStructure trineSpatialInclusion trineSpatialNormalize D.complexStructure

theorem contDiffOn_trineSpatialAmbientComplex (D : StripData trineProductForm) :
    ContDiffOn ℝ ∞ (trineSpatialAmbientComplex D) (univ ×ˢ Uₐ) :=
  contDiffOn_spatialAmbientStructure _ _ _ (sphereProductAmbientOpen (Fin 3)).isOpen
    contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize

theorem trineSpatialAmbientComplex_inclusion (D : StripData trineProductForm)
    (t : ℝ) (x : TrineProduct) (v : TangentSpace I₃ x) :
    trineSpatialAmbientComplex D (t, trineSpatialInclusion x) (dι x v) =
      dι x (D.complexStructure.tangentEndomorphism (t, x) v) :=
  spatialAmbientStructure_apply_inclusion _ _ _ (sphereProductAmbientOpen (Fin 3)).isOpen
    contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize
    (fun x _ ↦ trineSpatialInclusion_mem_ambientOpen x) trineSpatialNormalize_inclusion t x v

/-- The actual Hamiltonian vector field after ambient normalization and physical
readout. This is not a replacement round rotation or a linear height field. -/
def trineSpatialAmbientHamiltonian (D : StripData trineProductForm) (q : TimeAmbient) : Ambient :=
  let x := trineSpatialNormalize q.2
  dι x (trineProductForm.hamiltonianVectorField (fun p ↦ D.hamiltonian (q.1, p)) x)

theorem trineSpatialAmbientHamiltonian_inclusion (D : StripData trineProductForm)
    (t : ℝ) (x : TrineProduct) :
    trineSpatialAmbientHamiltonian D (t, trineSpatialInclusion x) = dι x (chordVectorField D t x) := by
  change (fun p : TrineProduct ↦ dι p (chordVectorField D t p))
    (trineSpatialNormalize (trineSpatialInclusion x)) = _
  rw [trineSpatialNormalize_inclusion]

/-- Joint smoothness in the true time-dependent datum follows from the actual
Hamiltonian vector field, with no affine coefficient assumption. -/
theorem contDiffOn_trineSpatialAmbientHamiltonian (D : StripData trineProductForm) :
    ContDiffOn ℝ ∞ (trineSpatialAmbientHamiltonian D) (univ ×ˢ Uₐ) := by
  let X (q : ℝ × TrineProduct) : TangentBundle I₃ TrineProduct := ⟨q.2, chordVectorField D q.1 q.2⟩
  have hσ := isSymplectic_trineProductForm.isNondegenerate
  have hH : ContMDiff ((𝓘(ℝ)).prod I₃) 𝓘(ℝ) (∞ + 1)
      (Function.uncurry (fun t p ↦ D.hamiltonian (t, p))) := D.hamiltonian.contMDiff
  have hX : ContMDiff ((𝓘(ℝ)).prod I₃) (I₃).tangent ∞ X :=
    hσ.contMDiff_hamiltonianVectorField_uncurry (J := 𝓘(ℝ)) (n := ∞) (by simp) hH
  let U : Set TimeAmbient := univ ×ˢ Uₐ
  have ht : ContMDiffOn 𝓘(ℝ, TimeAmbient) 𝓘(ℝ) ∞ (Prod.fst : TimeAmbient → ℝ) U :=
    contDiff_fst.contDiffOn.contMDiffOn
  have hy : ContMDiffOn 𝓘(ℝ, TimeAmbient) Iₐ ∞ (Prod.snd : TimeAmbient → Ambient) U :=
    contDiff_snd.contDiffOn.contMDiffOn
  have hn := contMDiffOn_trineSpatialNormalize.comp hy (fun _ hz ↦ hz.2)
  have hN := ht.prodMk hn
  have h := (contMDiff_trineSpatialInclusion.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn
    (hX.comp_contMDiffOn hN)
  refine h.contDiffOn.congr fun q _ ↦ ?_
  exact (mvfderiv_apply_eq_mfderiv_apply trineSpatialInclusion (trineSpatialNormalize q.2)
    (chordVectorField D q.1 (trineSpatialNormalize q.2))).symm

variable (f : C(Square, TrineProduct))

/-- The true horizontal derivative of the finite physical tube. -/
def trineSpatialResidualHorizontal (q : FeaturePoint) : Features →L[ℝ] Ambient :=
  (fderiv ℝ (trineSpatialResidualAmbient f) q).comp (ContinuousLinearMap.inl ℝ Features Fibre)

theorem contDiff_trineSpatialResidualHorizontal : ContDiff ℝ ∞ (trineSpatialResidualHorizontal f) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_trineSpatialResidualAmbient f)).2.clm_comp contDiff_const

/-- Read physical tangent vectors using the Gram inverse of the genuine fibre differential. -/
def trineSpatialResidualRead (q : FeaturePoint) : Ambient →L[ℝ] Fibre :=
  spatialGramLeftInverse trineSpatialResidualFibreHilbert trineSpatialResidualAmbientHilbert
    (fiberDerivative (trineSpatialResidualAmbient f) q)

theorem trineSpatialResidualRead_apply (q : FeaturePoint) (hq : q ∈ trineSpatialResidualDomain f)
    (v : Fibre) : trineSpatialResidualRead f q (fiberDerivative (trineSpatialResidualAmbient f) q v) = v :=
  spatialGramLeftInverse_apply _ _ _ hq.1 v

theorem contDiffOn_trineSpatialResidualRead :
    ContDiffOn ℝ ∞ (trineSpatialResidualRead f) (trineSpatialResidualDomain f) :=
  (contDiffOn_spatialGramLeftInverse (n := ⊤) trineSpatialResidualFibreHilbert
    trineSpatialResidualAmbientHilbert).comp (contDiff_trineSpatialResidualVertical f).contDiffOn
      (fun _ h ↦ h.1)

variable (D : StripData trineProductForm)

/-- The principal coefficient of the actual nonlinear equation at the
finite displaced position. -/
def trineSpatialResidualPrincipal (q : JetPoint) : Fibre →L[ℝ] Fibre :=
  let a := trineSpatialResidualPrimary q
  (trineSpatialResidualRead f a).comp
    ((trineSpatialAmbientComplex D (a.1.1, trineSpatialResidualAmbient f a)).comp
      (fiberDerivative (trineSpatialResidualAmbient f) a))

/-- The true spatial zeroth residual, holding the chart displacement fixed
in its two horizontal derivatives. -/
def trineSpatialResidualZeroth (q : JetPoint) : Fibre :=
  let a := trineSpatialResidualPrimary q
  let H := trineSpatialResidualHorizontal f a
  let z := (a.1.1, trineSpatialResidualAmbient f a)
  trineSpatialResidualRead f a
    (H q.1.2.1 + trineSpatialAmbientComplex D z
      (H q.1.2.2 - trineSpatialAmbientHamiltonian D z))

private theorem contDiff_trineSpatialResidual_timeAmbient :
    ContDiff ℝ ∞ (fun q : JetPoint ↦ ((trineSpatialResidualPrimary q).1.1,
      trineSpatialResidualAmbient f (trineSpatialResidualPrimary q))) :=
  ((contDiff_fst.comp contDiff_fst).comp contDiff_trineSpatialResidualPrimary).prodMk
    ((contDiff_trineSpatialResidualAmbient f).comp contDiff_trineSpatialResidualPrimary)

private theorem trineSpatialResidual_timeAmbient_mapsTo :
    MapsTo (fun q : JetPoint ↦ ((trineSpatialResidualPrimary q).1.1,
      trineSpatialResidualAmbient f (trineSpatialResidualPrimary q)))
      (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f) (univ ×ˢ Uₐ) :=
  fun _ h ↦ ⟨mem_univ _, h.2⟩

theorem contDiffOn_trineSpatialResidualPrincipal :
    ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal f D)
      (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f) := by
  let U : Set JetPoint := trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f
  have hp : ContDiffOn ℝ ∞ trineSpatialResidualPrimary U := contDiff_trineSpatialResidualPrimary.contDiffOn
  have hm : MapsTo trineSpatialResidualPrimary U (trineSpatialResidualDomain f) := fun _ h ↦ h
  have hR := (contDiffOn_trineSpatialResidualRead f).comp hp hm
  have hJ := (contDiffOn_trineSpatialAmbientComplex D).comp
    (contDiff_trineSpatialResidual_timeAmbient f).contDiffOn (trineSpatialResidual_timeAmbient_mapsTo f)
  have hV := (contDiff_trineSpatialResidualVertical f).comp_contDiffOn hp
  exact hR.clm_comp (hJ.clm_comp hV)

theorem contDiffOn_trineSpatialResidualZeroth :
    ContDiffOn ℝ ∞ (trineSpatialResidualZeroth f D)
      (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f) := by
  let U : Set JetPoint := trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f
  have hp : ContDiffOn ℝ ∞ trineSpatialResidualPrimary U := contDiff_trineSpatialResidualPrimary.contDiffOn
  have hm : MapsTo trineSpatialResidualPrimary U (trineSpatialResidualDomain f) := fun _ h ↦ h
  have hR := (contDiffOn_trineSpatialResidualRead f).comp hp hm
  have hJ := (contDiffOn_trineSpatialAmbientComplex D).comp
    (contDiff_trineSpatialResidual_timeAmbient f).contDiffOn (trineSpatialResidual_timeAmbient_mapsTo f)
  have hX := (contDiffOn_trineSpatialAmbientHamiltonian D).comp
    (contDiff_trineSpatialResidual_timeAmbient f).contDiffOn (trineSpatialResidual_timeAmbient_mapsTo f)
  have hH := (contDiff_trineSpatialResidualHorizontal f).comp_contDiffOn hp
  have hs : ContDiffOn ℝ ∞ (fun q : JetPoint ↦ q.1.2.1) U := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : JetPoint ↦ q.1.2.2) U := by fun_prop
  exact hR.clm_apply ((hH.clm_apply hs).add (hJ.clm_apply ((hH.clm_apply ht).sub hX)))

end JainFirst.Pairwise.TrineAmbient
