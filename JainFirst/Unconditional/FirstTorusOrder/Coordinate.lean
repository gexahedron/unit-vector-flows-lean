module

public import JainFirst.Pairwise.NativeCoefficientGauge
public import JainFirst.Pairwise.TrineAmbientOtherCircle
public import JainFirst.Native.BlockC2ClassNaturality
import all JainFirst.Pairwise.TrineAmbientOtherCircle
import all JainFirst.Native.BlockC2ClassNaturality
import all TauCeti.Topology.Category.TopPair

public import JainFirst.Pairwise.NativeVertexSwapDegrees
public import JainFirst.Pairwise.NativeGraphDegrees
import all JainFirst.Pairwise.NativeGraphDegrees
import all JainFirst.Pairwise.NativeGraphCoefficientTopology

/-! Any ordering of three darts gives the same doubled degree on each actual dart. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Unconditional.FirstTorusOrder

open JainFirst.Pairwise JainFirst.Pairwise.NativeTrineWeights
  JainFirst.Pairwise.NativeTorusWeights JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.CanonicalDoubleWeights JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable (σ : Equiv.Perm (Fin 3))

def permute : C(TrineProduct,TrineProduct) :=
  (trineSphereProjection (σ 0)).prodMk
    ((trineSphereProjection (σ 1)).prodMk (trineSphereProjection (σ 2)))

theorem projection (i : Fin 3) :
    (trineSphereProjection i).comp (permute σ) = trineSphereProjection (σ i) := by
  fin_cases i <;> rfl

theorem preserves {p : TrineProduct} (hp : trineMomentCoordinates p = 0) :
    trineMomentCoordinates (permute σ p) = 0 := by
  have ht (x : TrineProduct) : trineMomentCoordinates x = 0 ↔
      (∑ i, (trineSphereProjection i x : Vec3)) = 0 := by
    rw [trineMomentCoordinates_eq_zero_iff_mem_trine]
    have h : (fun i ↦ trineSphereProjection i x) = ![x.1,x.2.1,x.2.2] := by
      funext i
      fin_cases i <;> rfl
    rw [← h]
    rfl
  rw [ht]
  have h (i : Fin 3) : trineSphereProjection i (permute σ p) = trineSphereProjection (σ i) p :=
    DFunLike.congr_fun (projection σ i) p
  simp_rw [h]
  exact (Equiv.sum_comp σ (fun i ↦ (trineSphereProjection i p : Vec3))).trans ((ht p).mp hp)

def permutePair : trinePair ⟶ trinePair :=
  TopPair.ofSubsetMap (TopCat.ofHom (permute σ)) (fun _ hp ↦ preserves σ hp)

def absolute : IntegralSecondHomology TrineProduct →ₗ[ℤ] IntegralSecondHomology TrineProduct :=
  ContinuousMap.singularHomologyMap ℤ 2 (permute σ)

def relative : IntegralTrineRelativeSecondHomology →ₗ[ℤ] IntegralTrineRelativeSecondHomology :=
  (TopPair.singularHomologyMap (permutePair σ) Zₘ 2).hom

theorem natural (s : IntegralSecondHomology TrineProduct) :
    relative σ ((trinePair.singularHomologyπ Zₘ 2).hom s) =
      (trinePair.singularHomologyπ Zₘ 2).hom (absolute σ s) := by
  have h := TopPair.singularHomologyπ_naturality (permutePair σ) Zₘ 2
  rw [show TopPair.Hom.fst (permutePair σ) = TopCat.ofHom (permute σ) from rfl] at h
  exact (congrArg (fun f ↦ f.hom s) h).symm

theorem lift_permute (B : IntegralTrineRelativeSecondHomology) :
    nativeTrineDoubleLift (relative σ B) = absolute σ (nativeTrineDoubleLift B) :=
  doubleLift_natural _ nativeTrineInclusion_injective nativeTrineDouble_exists
    (relative σ).toAddMonoidHom (absolute σ).toAddMonoidHom (natural σ) B

theorem degree_permute (B : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    nativeTrineDoubleDegrees (relative σ B) i = nativeTrineDoubleDegrees B (σ i) := by
  simp only [nativeTrineDoubleDegrees, AddMonoidHom.comp_apply, lift_permute]
  let s := nativeTrineDoubleLift B
  change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i)
    (ContinuousMap.singularHomologyMap ℤ 2 (permute σ) s)) =
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection (σ i)) s)
  rw [← ContinuousMap.singularHomologyMap_comp, projection]

end JainFirst.Unconditional.FirstTorusOrder
