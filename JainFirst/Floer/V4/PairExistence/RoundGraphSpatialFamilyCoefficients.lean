module

public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization

/-! The original graph tube coefficient readout is jointly smooth in the true
target almost complex family and the finite geometric features. -/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V E Λ : Type} [Fintype V] [Fintype E] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "JType" => ContMDiffAlmostComplexStructureFamily Iₛ P 𝓘(ℝ) ℝ ⊤
local notation "dom" => roundGraphSpatialCoefficientDomain G φ u
local notation "primary" => roundGraphSpatialPrimary
local notation "actual" => roundGraphSpatialAmbient G φ u
local notation "relDom" => Set.prod (Set.univ : Set Λ) (Set.preimage roundGraphSpatialPrimary dom)

variable (J : Λ → ContMDiffAlmostComplexStructureFamily
  (sphereProductModel (Dart E)) (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (hJ : JointStripComplexSmooth J)

include hJ in
/-- Joint smoothness of the actual operator on the sphere ambient extension. -/
theorem contDiffOn_roundGraphSpatialComplex_family :
    ContDiffOn ℝ ∞ (fun p : Λ × (Features × Fibre) ↦ roundGraphSpatialComplex G φ u (J p.1) p.2)
      (univ ×ˢ dom) := by
  let L (q : Λ × (Features × Fibre)) : Λ × (ℝ × Ambient) := (q.1, q.2.1.1, actual q.2)
  have hp : ContDiff ℝ ∞ L := by
    exact contDiff_fst.prodMk (((contDiff_fst.comp contDiff_fst).comp contDiff_snd).prodMk
      ((contDiff_roundGraphSpatialAmbient G φ u).comp contDiff_snd))
  apply (contDiffOn_roundSpatialAmbientStructure_family D J hJ).comp hp.contDiffOn
  exact fun _ h ↦ ⟨mem_univ _, mem_univ _, h.2.2⟩

include hJ in
/-- The actual principal coefficient depends smoothly on both the Banach
parameter and the full finite geometric jet features. -/
theorem contDiffOn_roundGraphSpatialPrincipal_family :
    ContDiffOn ℝ ∞ (fun q : Λ × (Jets × Fibre) ↦ roundGraphSpatialPrincipal G φ u (J q.1) q.2) relDom := by
  let a (q : Λ × (Jets × Fibre)) := primary q.2
  have ha : ContDiff ℝ ∞ a := contDiff_roundGraphSpatialPrimary.comp contDiff_snd
  have hR := (contDiffOn_roundGraphSpatialRead G φ u).comp ha.contDiffOn
    (show MapsTo a relDom dom from fun _ h ↦ h.2)
  have hC := (contDiffOn_roundGraphSpatialComplex_family G φ u J hJ).comp
    (contDiff_fst.prodMk ha).contDiffOn
    (show MapsTo (fun q : Λ × (Jets × Fibre) ↦ (q.1, a q)) relDom (univ ×ˢ dom)
      from fun _ h ↦ ⟨mem_univ _, h.2⟩)
  have hD := (contDiff_roundGraphSpatialVertical G φ u).comp_contDiffOn (s := relDom) ha.contDiffOn
  exact hR.clm_comp (hC.clm_comp hD)

include hJ in
/-- The actual unfactored residual is also jointly smooth. It includes the
Hamiltonian vector field and need only vanish at the reference parameter. -/
theorem contDiffOn_roundGraphSpatialZerothResidual_family :
    ContDiffOn ℝ ∞
      (fun q : Λ × (Jets × Fibre) ↦ roundGraphSpatialZerothResidual G φ u (J q.1) q.2) relDom := by
  let a (q : Λ × (Jets × Fibre)) := primary q.2
  have ha : ContDiff ℝ ∞ a := contDiff_roundGraphSpatialPrimary.comp contDiff_snd
  have hR := (contDiffOn_roundGraphSpatialRead G φ u).comp ha.contDiffOn
    (show MapsTo a relDom dom from fun _ h ↦ h.2)
  have hC := (contDiffOn_roundGraphSpatialComplex_family G φ u J hJ).comp
    (contDiff_fst.prodMk ha).contDiffOn
    (show MapsTo (fun q : Λ × (Jets × Fibre) ↦ (q.1, a q)) relDom (univ ×ˢ dom)
      from fun _ h ↦ ⟨mem_univ _, h.2⟩)
  have hH := (contDiff_roundGraphSpatialHorizontal G φ u).comp_contDiffOn ha.contDiffOn (s := relDom)
  have hs : ContDiffOn ℝ ∞ (fun q : Λ × (Jets × Fibre) ↦ q.2.1.2.1) relDom := by fun_prop
  have ht : ContDiffOn ℝ ∞ (fun q : Λ × (Jets × Fibre) ↦ q.2.1.2.2) relDom := by fun_prop
  have hv := ((spatialAmbientHeightField D (roundGraphHeightAxes G φ X Y)).contDiff.comp
    ((contDiff_roundGraphSpatialAmbient G φ u).comp ha)).contDiffOn (s := relDom)
  exact hR.clm_apply ((hH.clm_apply hs).add (hC.clm_apply ((hH.clm_apply ht).sub hv)))

/-- Equality of the genuine vertical tangent operators at the actual tube
point gives equality of the physical background coefficients there. -/
theorem roundGraphSpatialZerothResidual_eq_of_tangentEndomorphism
    (J K : JType) (q : Jets × Fibre) (y : P)
    (hy : actual (primary q) = sphereProductInclusion D y)
    (h : J.tangentEndomorphism ((primary q).1.1, y) =
      K.tangentEndomorphism ((primary q).1.1, y)) :
    roundGraphSpatialZerothResidual G φ u J q = roundGraphSpatialZerothResidual G φ u K q := by
  have hcomplex : roundGraphSpatialComplex G φ u J (primary q) =
      roundGraphSpatialComplex G φ u K (primary q) := by
    change roundSpatialAmbientStructure D J ((primary q).1.1, actual (primary q)) =
      roundSpatialAmbientStructure D K ((primary q).1.1, actual (primary q))
    rw [hy]
    unfold roundSpatialAmbientStructure spatialAmbientStructure
    dsimp only [Prod.fst, Prod.snd]
    rw [sphereProductNormalize_inclusion D, h]
  simp only [roundGraphSpatialZerothResidual, hcomplex]

end JainFirst.Floer.V4
