module

public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Concrete finite coefficients of the fixed-pair native continuation chart

The physical trine/equator tube is unchanged. Its coefficient feature
gains one bounded longitudinal component, while the two differentiated
horizontal features remain the actual geometric tube jets.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Uₐ" => (sphereProductAmbientOpen (Fin 3) : Set Ambient)
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)

/-- Length value, followed by the two actual native geometric feature jets
and the native physical position, as in the original compact tube. -/
abbrev TrineContinuationSpatialJets := ℝ × TrineSpatialJetFeatures
local notation "Jets" => TrineContinuationSpatialJets
local notation "JetPoint" => (Jets × Fibre)

/-- Forget the source length and horizontal jets when taking a vertical
derivative of the geometric tubular map. -/
def trineContinuationSpatialPrimary (p : JetPoint) : TrineSpatialFeatures × Fibre :=
  (p.1.2.1, p.2)

theorem contDiff_trineContinuationSpatialPrimary {n : ℕ∞ω} :
    ContDiff ℝ n trineContinuationSpatialPrimary :=
  (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd

variable (f : C(Square, TrineProduct)) (D : ContinuationData trineProductForm)

/-- Actual joint source coordinate and displaced ambient target. -/
def trineContinuationSpatialSourceAmbient (p : JetPoint) : Point × Ambient :=
  ((p.1.1, p.1.2.1.1), trineSpatialResidualAmbient f (trineContinuationSpatialPrimary p))

theorem contDiff_trineContinuationSpatialSourceAmbient :
    ContDiff ℝ ∞ (trineContinuationSpatialSourceAmbient f) := by
  let L : JetPoint → Point := fun p ↦ (p.1.1, p.1.2.1.1)
  have hL : ContDiff ℝ ∞ L := by fun_prop
  exact hL.prodMk ((contDiff_trineSpatialResidualAmbient f).comp contDiff_trineContinuationSpatialPrimary)

/-- The true jointly length/time dependent structure read through the
physical inclusion and radial normalization. -/
def trineContinuationSpatialAmbientComplex : (Point × Ambient) → Ambient →L[ℝ] Ambient :=
  continuationSpatialAmbientStructure trineSpatialInclusion trineSpatialNormalize D.complexStructure

theorem contDiffOn_trineContinuationSpatialAmbientComplex :
    ContDiffOn ℝ ∞ (trineContinuationSpatialAmbientComplex D) (univ ×ˢ Uₐ) :=
  contDiffOn_continuationSpatialAmbientStructure _ _ _ (sphereProductAmbientOpen (Fin 3)).isOpen
    contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize

theorem trineContinuationSpatialAmbientComplex_inclusion (w : Point) (x : TrineProduct)
    (v : TangentSpace I₃ x) :
    trineContinuationSpatialAmbientComplex D (w, trineSpatialInclusion x) (dι x v) =
      dι x (D.complexStructure.tangentEndomorphism (w, x) v) :=
  continuationSpatialAmbientStructure_apply_inclusion _ _ _ (sphereProductAmbientOpen (Fin 3)).isOpen
    contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize
    (fun x _ ↦ trineSpatialInclusion_mem_ambientOpen x) trineSpatialNormalize_inclusion w x v

/-- The extension of a genuine continuation Hamiltonian, including an actual
compact-core perturbation, rather than a substituted round-height field. -/
def trineContinuationSpatialAmbientHamiltonian
    (K : ContinuationHamiltonian I₃ TrineProduct) : (Point × Ambient) → Ambient :=
  continuationSpatialAmbientHamiltonian (form := trineProductForm) trineSpatialInclusion trineSpatialNormalize K

theorem contDiffOn_trineContinuationSpatialAmbientHamiltonian
    (K : ContinuationHamiltonian I₃ TrineProduct) :
    ContDiffOn ℝ ∞ (trineContinuationSpatialAmbientHamiltonian K) (univ ×ˢ Uₐ) :=
  contDiffOn_continuationSpatialAmbientHamiltonian _ _ isSymplectic_trineProductForm.isNondegenerate
    contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize K

theorem trineContinuationSpatialAmbientHamiltonian_inclusion
    (K : ContinuationHamiltonian I₃ TrineProduct) (w : Point) (x : TrineProduct) :
    trineContinuationSpatialAmbientHamiltonian K (w, trineSpatialInclusion x) =
      dι x (trineProductForm.hamiltonianVectorField (fun p ↦ K (w,p)) x) :=
  continuationSpatialAmbientHamiltonian_apply_inclusion _ _ K trineSpatialNormalize_inclusion w x

/-- The principal coefficient at a true displaced continuation state. -/
def trineContinuationSpatialPrincipal (q : JetPoint) : Fibre →L[ℝ] Fibre :=
  let p := trineContinuationSpatialPrimary q
  (trineSpatialResidualRead f p).comp
    ((trineContinuationSpatialAmbientComplex D (trineContinuationSpatialSourceAmbient f q)).comp
      (fiberDerivative (trineSpatialResidualAmbient f) p))

/-- The real nonlinear continuation displacement term, retaining both
horizontal derivatives at the actual source and its true Hamiltonian. -/
def trineContinuationSpatialZeroth (q : JetPoint) : Fibre :=
  let p := trineContinuationSpatialPrimary q
  let H := trineSpatialResidualHorizontal f p
  let z := trineContinuationSpatialSourceAmbient f q
  trineSpatialResidualRead f p
    (H q.1.2.2.1 + trineContinuationSpatialAmbientComplex D z
      (H q.1.2.2.2 - trineContinuationSpatialAmbientHamiltonian D.hamiltonian z))

local notation "U" => (trineContinuationSpatialPrimary ⁻¹' trineSpatialResidualDomain f)

private theorem trineContinuationSpatialSourceAmbient_mapsTo :
    MapsTo (trineContinuationSpatialSourceAmbient f) U (univ ×ˢ Uₐ) :=
  fun _ h ↦ ⟨mem_univ _, h.2⟩

theorem contDiffOn_trineContinuationSpatialPrincipal :
    ContDiffOn ℝ ∞ (trineContinuationSpatialPrincipal f D) U := by
  have hp : ContDiffOn ℝ ∞ trineContinuationSpatialPrimary U := contDiff_trineContinuationSpatialPrimary.contDiffOn
  have hm : MapsTo trineContinuationSpatialPrimary U (trineSpatialResidualDomain f) := fun _ h ↦ h
  have hR := (contDiffOn_trineSpatialResidualRead f).comp hp hm
  have hJ := (contDiffOn_trineContinuationSpatialAmbientComplex D).comp
    (contDiff_trineContinuationSpatialSourceAmbient f).contDiffOn (trineContinuationSpatialSourceAmbient_mapsTo f)
  have hV := (contDiff_trineSpatialResidualVertical f).comp_contDiffOn hp
  exact hR.clm_comp (hJ.clm_comp hV)

theorem contDiffOn_trineContinuationSpatialZeroth :
    ContDiffOn ℝ ∞ (trineContinuationSpatialZeroth f D) U := by
  have hp : ContDiffOn ℝ ∞ trineContinuationSpatialPrimary U := contDiff_trineContinuationSpatialPrimary.contDiffOn
  have hm : MapsTo trineContinuationSpatialPrimary U (trineSpatialResidualDomain f) := fun _ h ↦ h
  have hR := (contDiffOn_trineSpatialResidualRead f).comp hp hm
  have hJ := (contDiffOn_trineContinuationSpatialAmbientComplex D).comp
    (contDiff_trineContinuationSpatialSourceAmbient f).contDiffOn (trineContinuationSpatialSourceAmbient_mapsTo f)
  have hX := (contDiffOn_trineContinuationSpatialAmbientHamiltonian D.hamiltonian).comp
    (contDiff_trineContinuationSpatialSourceAmbient f).contDiffOn (trineContinuationSpatialSourceAmbient_mapsTo f)
  have hH := (contDiff_trineSpatialResidualHorizontal f).comp_contDiffOn hp
  have hs : ContDiffOn ℝ ∞ (fun q : JetPoint ↦ q.1.2.2.1) U := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : JetPoint ↦ q.1.2.2.2) U := by fun_prop
  exact hR.clm_apply ((hH.clm_apply hs).add (hJ.clm_apply ((hH.clm_apply ht).sub hX)))

end JainFirst.Pairwise.TrineAmbient
