module

public import JainFirst.Pairwise.NativeTorusPoleDegrees
public import JainFirst.Pairwise.SphereCylinder
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-! Native connectedness and vanishing of the first relative homology. These
are the only hypotheses needed to turn our actual relative characters into
ordinary relative cohomology classes over the original coefficient group. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Set TauCeti

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights SphereCylinder
local notation "Zₘ" => ModuleCat.of ℤ ℤ

def zeroHeight : Height := ⟨0, by norm_num⟩

theorem continuous_equatorPoint : Continuous (point zeroHeight) := by
  exact continuous_subtype_val.comp
    (continuous_pointNonpolar.comp (continuous_const.prodMk continuous_id))

private theorem exists_equatorPoint (p : UnitSphere) (hp : (p : Vec3) 2 = 0) :
    ∃ u : Circle, point zeroHeight u = p := by
  let q : Nonpolar := ⟨p, by rw [hp]; norm_num⟩
  have h := congrArg Subtype.val (pointNonpolar_height_longitude q)
  have hq : height q = zeroHeight := Subtype.ext hp
  rw [hq] at h
  exact ⟨longitude q, h⟩

/-- The actual native torus is the continuous image of three unit circles. -/
def nativeTorusParam : C(Circle × Circle × Circle, nativeTorus) :=
  ⟨fun u => ⟨(point zeroHeight u.1, point zeroHeight u.2.1, point zeroHeight u.2.2), by
      intro i
      fin_cases i <;> rfl⟩,
    ((continuous_equatorPoint.comp continuous_fst).prodMk
      ((continuous_equatorPoint.comp continuous_snd.fst).prodMk
        (continuous_equatorPoint.comp continuous_snd.snd))).subtype_mk
      (by intro u i; fin_cases i <;> rfl)⟩

/-- Every point of the actual native torus has unit-circle coordinates. -/
theorem nativeTorusParam_surjective : Function.Surjective nativeTorusParam := by
  intro p
  obtain ⟨u, hu⟩ := exists_equatorPoint p.val.1 (p.property 0)
  obtain ⟨v, hv⟩ := exists_equatorPoint p.val.2.1 (p.property 1)
  obtain ⟨w, hw⟩ := exists_equatorPoint p.val.2.2 (p.property 2)
  refine ⟨(u, v, w), Subtype.ext ?_⟩
  change (point zeroHeight u, point zeroHeight v, point zeroHeight w) = p.val
  rw [hu, hv, hw]

/-- Connectedness is established for the actual native torus carrier. -/
instance nativeTorusPathConnected : PathConnectedSpace nativeTorus :=
  nativeTorusParam_surjective.pathConnectedSpace nativeTorusParam.continuous

/-- Connectedness of the actual native trine follows from its already checked projective model. -/
theorem nativeTrine_pathConnected : PathConnectedSpace TrineLevel :=
  trineTopologicalHomeomorphRealProjectiveThree.symm.pathConnectedSpace

/-- The native ambient sphere product has zero integral first homology. -/
theorem nativeAmbient_homologyOne_zero :
    IsZero ((TopCat.toSSet.obj (TopCat.of TrineProduct)).homology Zₘ 1) := by
  let : SimplyConnectedSpace UnitSphere :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let : SimplyConnectedSpace TrineProduct := by
    change SimplyConnectedSpace (UnitSphere × UnitSphere × UnitSphere)
    infer_instance
  let x : TrineProduct := commonCircleCap false 0
  let : Subsingleton (Group.Abelianization (FundamentalGroup TrineProduct x)) :=
    (Group.Abelianization.surjective_of _).subsingleton
  change IsZero (((singularChains ℤ).obj (TopCat.of TrineProduct)).homology 1)
  have := (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of TrineProduct) x).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- A connected boundary condition in an ambient space with H₁=0 has relative H₁=0.
Only the source augmentation in degree zero needs to be an isomorphism. -/
theorem relativeHomologyOne_zero_of_connected (P : TopPair.{0})
    [PathConnectedSpace P.snd]
    (hX : IsZero ((TopCat.toSSet.obj P.fst).homology Zₘ 1)) :
    IsZero (P.singularHomology Zₘ 1) := by
  have he : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) Zₘ 1) := hX.epi _
  have hc : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) Zₘ 0 ≫
      (TopCat.toSSet.obj P.fst).homology₀ε Zₘ) := by
    rw [SSet.homologyMap_homology₀ε]
    infer_instance
  have hm : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) Zₘ 0) :=
    mono_of_mono_fac (SSet.homologyMap_homology₀ε Zₘ (TopCat.toSSet.map P.map))
  exact P.isZero_singularHomology_of_epi_of_mono Zₘ rfl he hm

/-- The actual trine relative group in degree one vanishes. -/
theorem nativeTrine_relativeHomologyOne_zero : IsZero (trinePair.singularHomology Zₘ 1) := by
  let : PathConnectedSpace trinePair.snd := by
    change PathConnectedSpace TrineLevel
    exact nativeTrine_pathConnected
  exact relativeHomologyOne_zero_of_connected trinePair nativeAmbient_homologyOne_zero

/-- The actual torus relative group in degree one vanishes. -/
theorem nativeTorus_relativeHomologyOne_zero : IsZero (nativeTorusPair.singularHomology Zₘ 1) := by
  let : PathConnectedSpace nativeTorusPair.snd := by
    change PathConnectedSpace nativeTorus
    infer_instance
  exact relativeHomologyOne_zero_of_connected nativeTorusPair nativeAmbient_homologyOne_zero

end JainFirst.Pairwise.NativeTorusWeights
