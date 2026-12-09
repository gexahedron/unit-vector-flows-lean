module

public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients

/-!
# Joint coefficients on the original trine tube

A jointly smooth family of compatible structures with fixed Hamiltonian
gives jointly smooth principal and zeroth-order coefficients on the exact
finite-feature domain used by the original completed spatial section.
The parameter space may be any normed real vector space.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => Fin 3 → Vec3
local notation "Square" => ChordInterval × ChordInterval
local notation "Jets" => TrineSpatialJetFeatures
local notation "JetPoint" => Jets × Fibre
local notation "Uₐ" => (sphereProductAmbientOpen (Fin 3) : Set Ambient)

variable (f : C(Square, TrineProduct)) (pair : Λ → StripData trineProductForm)

/-- Joint smoothness of the literal ambient extension of the varying
complex structure. -/
theorem contDiffOn_trineSpatialAmbientComplex_family
    (hJ : JointStripComplexSmooth (fun b ↦ (pair b).complexStructure)) :
    ContDiffOn ℝ ∞ (fun q : Λ × (ℝ × Ambient) ↦ trineSpatialAmbientComplex (pair q.1) q.2)
      (univ ×ˢ (univ ×ˢ Uₐ)) :=
  contDiffOn_spatialAmbientStructure_family trineSpatialInclusion trineSpatialNormalize
    (fun b ↦ (pair b).complexStructure) hJ (sphereProductAmbientOpen (Fin 3)).isOpen
      contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize

/-- The principal coefficients retain the same open fibre domain at every
Hilbert parameter; only the actual complex structure varies. -/
theorem contDiffOn_trineSpatialResidualPrincipal_family
    (hJ : JointStripComplexSmooth (fun b ↦ (pair b).complexStructure)) :
    ContDiffOn ℝ ∞
      (fun q : Λ × JetPoint ↦ trineSpatialResidualPrincipal f (pair q.1) q.2)
      (univ ×ˢ (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f)) := by
  let U : Set (Λ × JetPoint) := univ ×ˢ (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f)
  have hp : ContDiffOn ℝ ∞ (fun q : Λ × JetPoint ↦ trineSpatialResidualPrimary q.2) U :=
    (contDiff_trineSpatialResidualPrimary.comp contDiff_snd).contDiffOn
  have hm : MapsTo (fun q : Λ × JetPoint ↦ trineSpatialResidualPrimary q.2) U
      (trineSpatialResidualDomain f) := fun _ h ↦ h.2
  have hR := (contDiffOn_trineSpatialResidualRead f).comp hp hm
  have hX : ContDiff ℝ ∞ (fun q : Λ × JetPoint ↦
      (q.1, ((trineSpatialResidualPrimary q.2).1.1,
        trineSpatialResidualAmbient f (trineSpatialResidualPrimary q.2)))) :=
    contDiff_fst.prodMk ((contDiff_trineSpatialResidual_timeAmbient f).comp contDiff_snd)
  have hJ' := (contDiffOn_trineSpatialAmbientComplex_family pair hJ).comp (hX.contDiffOn (s := U))
    (fun _ h ↦ ⟨mem_univ _, mem_univ _, h.2.2⟩)
  have hV := (contDiff_trineSpatialResidualVertical f).comp_contDiffOn hp
  exact hR.clm_comp (hJ'.clm_comp hV)

/-- The zeroth residual uses the original Hamiltonian at every parameter,
and the same finite physical tube and horizontal derivatives. -/
theorem contDiffOn_trineSpatialResidualZeroth_family
    (base : StripData trineProductForm)
    (hH : ∀ b, (pair b).hamiltonian = base.hamiltonian)
    (hJ : JointStripComplexSmooth (fun b ↦ (pair b).complexStructure)) :
    ContDiffOn ℝ ∞
      (fun q : Λ × JetPoint ↦ trineSpatialResidualZeroth f (pair q.1) q.2)
      (univ ×ˢ (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f)) := by
  let U : Set (Λ × JetPoint) := univ ×ˢ (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f)
  have hp : ContDiffOn ℝ ∞ (fun q : Λ × JetPoint ↦ trineSpatialResidualPrimary q.2) U :=
    (contDiff_trineSpatialResidualPrimary.comp contDiff_snd).contDiffOn
  have hm : MapsTo (fun q : Λ × JetPoint ↦ trineSpatialResidualPrimary q.2) U
      (trineSpatialResidualDomain f) := fun _ h ↦ h.2
  have hR := (contDiffOn_trineSpatialResidualRead f).comp hp hm
  have hX : ContDiff ℝ ∞ (fun q : Λ × JetPoint ↦
      ((trineSpatialResidualPrimary q.2).1.1,
        trineSpatialResidualAmbient f (trineSpatialResidualPrimary q.2))) :=
    (contDiff_trineSpatialResidual_timeAmbient f).comp contDiff_snd
  have hJ' := (contDiffOn_trineSpatialAmbientComplex_family pair hJ).comp
    ((contDiff_fst.prodMk hX).contDiffOn (s := U)) (fun _ h ↦ ⟨mem_univ _, mem_univ _, h.2.2⟩)
  have hHam := (contDiffOn_trineSpatialAmbientHamiltonian base).comp (hX.contDiffOn (s := U))
    (fun _ h ↦ ⟨mem_univ _, h.2.2⟩)
  have hH' := (contDiff_trineSpatialResidualHorizontal f).comp_contDiffOn hp
  have hs : ContDiffOn ℝ ∞ (fun q : Λ × JetPoint ↦ q.2.1.2.1) U := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : Λ × JetPoint ↦ q.2.1.2.2) U := by fun_prop
  have h := hR.clm_apply ((hH'.clm_apply hs).add (hJ'.clm_apply ((hH'.clm_apply ht).sub hHam)))
  refine h.congr fun q _ ↦ ?_
  unfold trineSpatialResidualZeroth trineSpatialAmbientHamiltonian
  rw [hH q.1]
  rfl

end JainFirst.Pairwise.TrineAmbient
