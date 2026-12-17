module

public import JainFirst.Pairwise.NativeVertexSwapDegrees
public import JainFirst.Pairwise.NativeTrineSymmetry
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import all TauCeti.Topology.Category.TopPair

/-!
# The native torus degree vector under the actual antipode

The antipode exchanges the two physical poles and reverses the relative
intersection degree. The proof uses the actual maps of pairs and the
surjection from absolute homology to the homology of the diagonal complement.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) Zₘ

/-- The actual simultaneous antipode on a pair of round spheres. -/
def spherePairAntipode : C(UnitSphere × UnitSphere, UnitSphere × UnitSphere) :=
  ⟨fun p ↦ (-p.1, -p.2), continuous_fst.neg.prodMk continuous_snd.neg⟩

/-- The antipode preserves the actual complement of the sphere diagonal. -/
def offDiagonalAntipodalPairMap : offDiagonalPair ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap (TopCat.ofHom spherePairAntipode) (by
    intro p hp h
    apply hp
    change -p.1 = -p.2 at h
    exact neg_injective h)

private theorem spherePairAntipode_degree (a : IntegralSecondHomology (UnitSphere × UnitSphere)) :
    diagonalAmbientDegree (ContinuousMap.singularHomologyMap ℤ 2 spherePairAntipode a) =
      -diagonalAmbientDegree a := by
  have hfst : (ContinuousMap.fst : C(UnitSphere × UnitSphere, UnitSphere)).comp
      spherePairAntipode = roundSphereAntipode.comp ContinuousMap.fst := rfl
  have hsnd : (ContinuousMap.snd : C(UnitSphere × UnitSphere, UnitSphere)).comp
      spherePairAntipode = roundSphereAntipode.comp ContinuousMap.snd := rfl
  have hneg (s : IntegralSecondHomology UnitSphere) :
      ContinuousMap.singularHomologyMap ℤ 2 roundSphereAntipode s = -s := by
    change (H₂).map (TopCat.ofHom roundSphereAntipode) s = -s
    rw [homologyTwo_antipode]
    rfl
  rw [diagonalAmbientDegree_def, Preadditive.add_comp]
  change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 ContinuousMap.fst
      (ContinuousMap.singularHomologyMap ℤ 2 spherePairAntipode a)) +
    orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 ContinuousMap.snd
      (ContinuousMap.singularHomologyMap ℤ 2 spherePairAntipode a)) =
    -(orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 ContinuousMap.fst a) +
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 ContinuousMap.snd a))
  rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp,
    hfst, hsnd, ContinuousMap.singularHomologyMap_comp,
    ContinuousMap.singularHomologyMap_comp, hneg, hneg, map_neg, map_neg, neg_add]

/-- Simultaneous antipodal composition reverses the actual diagonal relative degree. -/
theorem diagonalRelativeDegree_antipode
    (B : ↥(offDiagonalPair.singularHomology Zₘ 2)) :
    diagonalRelativeDegree (TopPair.singularHomologyMap offDiagonalAntipodalPairMap Zₘ 2 B) =
      -diagonalRelativeDegree B := by
  let : Epi (offDiagonalPair.singularHomologyπ Zₘ 2) := epi_offDiagonalHomologyπ
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective
    (offDiagonalPair.singularHomologyπ Zₘ 2)).mp inferInstance B
  have hn := TopPair.singularHomologyπ_naturality offDiagonalAntipodalPairMap Zₘ 2
  have hna := ConcreteCategory.congr_hom hn a
  change offDiagonalPair.singularHomologyπ Zₘ 2
      (ContinuousMap.singularHomologyMap ℤ 2 spherePairAntipode a) =
    TopPair.singularHomologyMap offDiagonalAntipodalPairMap Zₘ 2
      (offDiagonalPair.singularHomologyπ Zₘ 2 a) at hna
  rw [← hna]
  have he (s : IntegralSecondHomology (UnitSphere × UnitSphere)) :
      diagonalRelativeDegree (offDiagonalPair.singularHomologyπ Zₘ 2 s) =
        diagonalAmbientDegree s :=
    ConcreteCategory.congr_hom singularHomologyπ_comp_diagonalRelativeDegree s
  rw [he, he]
  exact spherePairAntipode_degree a

/-- The physical antipode exchanges the two chosen poles. -/
theorem nativePole_antipode (b : Bool) : -(nativePole (!b)) = nativePole b := by
  cases b <;> apply Subtype.ext <;> ext i <;> fin_cases i <;>
    simp [nativePole, OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_coe,
      OnePoint.sphereCoords_infty, Vec3]

/-- Sphere projections commute with the physical antipode. -/
theorem trineSphereProjection_antipode (i : Fin 3) :
    (trineSphereProjection i).comp trineAmbientAntipode =
      roundSphereAntipode.comp (trineSphereProjection i) := by
  fin_cases i <;> rfl

/-- The physical antipode preserves the actual native equator torus. -/
theorem nativeTorus_antipode_mem {p : TrineProduct} (hp : p ∈ nativeTorus) :
    trineAmbientAntipode p ∈ nativeTorus := by
  intro i
  have he := congrArg (fun f : C(TrineProduct, UnitSphere) ↦ f p)
    (trineSphereProjection_antipode i)
  change (trineSphereProjection i (trineAmbientAntipode p) : Vec3) 2 = 0
  change trineSphereProjection i (trineAmbientAntipode p) =
    roundSphereAntipode (trineSphereProjection i p) at he
  rw [he]
  change -(trineSphereProjection i p : Vec3) 2 = 0
  rw [hp i, neg_zero]

/-- The actual antipodal map of the torus pair. -/
def nativeTorusAntipodalPairMap : nativeTorusPair ⟶ nativeTorusPair :=
  TopPair.ofSubsetMap (TopCat.ofHom trineAmbientAntipode)
    (fun _ hp ↦ nativeTorus_antipode_mem hp)

/-- The physical antipode on integral relative torus homology. -/
def nativeTorusRelativeAntipode : NativeTorusH₂ →ₗ[ℤ] NativeTorusH₂ :=
  (TopPair.singularHomologyMap nativeTorusAntipodalPairMap Zₘ 2).hom

/-- The pole-pair square commutes with the literal exchange of the two poles. -/
theorem nativeTorusAntipodalPairMap_pole (i : Fin 3) (b : Bool) :
    nativeTorusAntipodalPairMap ≫ nativeTorusPolePairMap i b =
      nativeTorusPolePairMap i (!b) ≫ offDiagonalAntipodalPairMap := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro p
  apply Prod.ext
  · exact (nativePole_antipode b).symm
  · exact congrArg (fun f : C(TrineProduct, UnitSphere) ↦ f p)
      (trineSphereProjection_antipode i)

/-- Each pole intersection changes sign and exchanges its physical pole. -/
theorem nativeTorusPoleDegree_antipode (i : Fin 3) (b : Bool) (B : NativeTorusH₂) :
    nativeTorusPoleDegree i b (nativeTorusRelativeAntipode B) =
      -nativeTorusPoleDegree i (!b) B := by
  have h := congrArg (fun p ↦ TopPair.singularHomologyMap p Zₘ 2)
    (nativeTorusAntipodalPairMap_pole i b)
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at h
  have he := congrArg diagonalRelativeDegree (ConcreteCategory.congr_hom h B)
  change nativeTorusPoleDegree i b (nativeTorusRelativeAntipode B) =
    diagonalRelativeDegree (TopPair.singularHomologyMap offDiagonalAntipodalPairMap Zₘ 2
      (TopPair.singularHomologyMap (nativeTorusPolePairMap i (!b)) Zₘ 2 B)) at he
  rw [he, diagonalRelativeDegree_antipode]
  rfl

/-- The complete native torus degree vector is negated by the actual antipode. -/
theorem nativeTorusDegrees_antipode (B : NativeTorusH₂) :
    nativeTorusDegrees (nativeTorusRelativeAntipode B) = -nativeTorusDegrees B := by
  funext i
  change nativeTorusPoleDegree i false (nativeTorusRelativeAntipode B) +
      nativeTorusPoleDegree i true (nativeTorusRelativeAntipode B) =
    -(nativeTorusPoleDegree i false B + nativeTorusPoleDegree i true B)
  rw [nativeTorusPoleDegree_antipode, nativeTorusPoleDegree_antipode]
  change -nativeTorusPoleDegree i true B + -nativeTorusPoleDegree i false B = _
  abel

/-- The actual torus character is inverted by antipodal composition. -/
theorem nativeTorusCharacter_antipode {K : Type*} [Field K] (lambda : Fin 3 → Kˣ)
    (B : NativeTorusH₂) :
    nativeTorusCharacter lambda (nativeTorusRelativeAntipode B) =
      -nativeTorusCharacter lambda B := by
  simp only [nativeTorusCharacter, AddMonoidHom.comp_apply,
    nativeTorusDegrees_antipode, map_neg]

end JainFirst.Pairwise.NativeTorusWeights
