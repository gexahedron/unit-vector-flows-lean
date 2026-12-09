module

public import JainFirst.Floer.CompactifiedHamiltonianSeeds
public import JainFirst.Floer.ConsecutiveBlockSeedCompactSupport
public import JainFirst.Floer.ConsecutiveBlockSeedWeightedWindow
import all JainFirst.Floer.UnaryStripPerturbations

/-! Exact singleton actions use both original physical residual slots. Every
supported intrinsic transverse test is realized by one smooth compactified seed. -/

open Complex Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {σ : SmoothTwoForm I M} {n : ℕ} (d : PolygonDomain n) (S : SobolevData)

local notation "Iₛ" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) I)
local notation "Field" => C^∞⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,ℂ →L[ℝ] ℝ), ℂ →L[ℝ] ℝ⟯

/-- The full native Hamiltonian contribution of a single normalized seed in
a fixed physical residual, including both original varying source directions.
The supplied frame can include the original scalar cylindrical weight. -/
def polygonBlockSeedAction (Q : PolygonData d σ) (u : ℂ → M)
    (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B) (f : Field) (z : ℂ) : B :=
  let K := blockSeedHamiltonian n (fun ζ x ↦ f ((ζ : OnePoint ℂ),x)) d z
  frame z (Q.complexStructure z (u z) (σ.hamiltonianVectorField (fun x ↦ K x (S.first z)) (u z)) -
    σ.hamiltonianVectorField (fun x ↦ K x (Complex.I * S.first z)) (u z))

/-- The full native action is supported in the same finite physical window
for every member of the compact-source family. -/
theorem polygonBlockSeedAction_zero_off_compact (hn : 2 ≤ n)
    (Q : PolygonData d σ) (u : ℂ → M) (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B)
    (f : Field) {z : ℂ} (hz : z ∈ d.surface) (hOut : z ∉ blockBodyCompactSupport d) :
    polygonBlockSeedAction d S Q u frame f z = 0 := by
  have hη (x : M) := blockSeedHamiltonian_eq_zero_off_bodyCompactSupport
    (fun ζ y ↦ f ((ζ : OnePoint ℂ),y)) d hn hz hOut x
  simp [polygonBlockSeedAction,hη]

set_option maxHeartbeats 1800000 in
/-- Every intrinsic test is the pure transverse action of an actual
compactified seed, on the entire original punctured polygon. -/
theorem exists_polygonBlockSeedAction_eq_intrinsic (hn : 2 ≤ n) (hS : S.Valid d)
    (Q : PolygonData d σ) (u : ℂ → M) (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B)
    (G : ℂ → M → ℝ) (hG : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (uncurry G))
    (hSupp : tsupport (uncurry G) ⊆ blockSeedFreeRegion d hn ×ˢ (univ : Set M)) :
    ∃ f : Field, ∀ z ∈ d.surface,
      polygonBlockSeedAction d S Q u frame f z = -(frame z) (σ.hamiltonianVectorField (G z) (u z)) := by
  let K (z : ℂ) (x : M) := G z x • sourceTransverseCovector (S.first z)
  have hK (v : ℂ) :
      ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ K q.1 q.2 v) := by
    intro q
    by_cases hq : q ∈ tsupport (uncurry G)
    · have hqD := blockSeedFreeRegion_subset_openDisc d hn (hSupp hq).1
      have hqS := DiscBoundaryExpansion.openDisc_subset_surface d hqD
      have hFirst := (hS.1 q.1 hqS).contDiffAt
        (mem_of_superset (Metric.isOpen_ball.mem_nhds hqD) (DiscBoundaryExpansion.openDisc_subset_surface d))
      have hA : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (v / S.first z).im) q.1 :=
        Complex.imCLM.contDiff.contDiffAt.comp q.1
          (UnaryStrip.contDiffAt_complex_div contDiffAt_const hFirst (S.first_ne_zero_of_valid hS hqS))
      have hA' := hA.contMDiffAt.comp q (contMDiffAt_fst (I := 𝓘(ℝ,ℂ)) (J := I))
      refine (hG.contMDiffAt.mul hA').congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      change K p.1 p.2 v = G p.1 p.2 * (v / S.first p.1).im
      simp only [K,smul_apply,smul_eq_mul,sourceTransverseCovector_apply,div_eq_mul_inv]
      rw [mul_comm (S.first p.1)⁻¹ v]
    · have hq' : ∀ᶠ p in 𝓝 q, p ∉ tsupport (uncurry G) :=
        (isClosed_closure.isOpen_compl : IsOpen (tsupport (uncurry G))ᶜ).mem_nhds hq
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hq'] with p hp
      have hG0 : G p.1 p.2 = 0 := show (uncurry G) p = 0 from image_eq_zero_of_notMem_tsupport hp
      simp only [K,hG0,zero_smul,zero_apply]
  have hSupport (z : ℂ) (hz : z ∉ blockSeedFreeRegion d hn) (x : M) : K z x = 0 := by
    have hNot : (z,x) ∉ tsupport (uncurry G) := fun h ↦ hz (hSupp h).1
    have hZero : G z x = 0 := show (uncurry G) (z,x) = 0 from image_eq_zero_of_notMem_tsupport hNot
    simp only [K,hZero,zero_smul]
  obtain ⟨f,hf⟩ := exists_blockSeedHamiltonian_eq_compactified_covector d hn K hK hSupport
  refine ⟨f,fun z hz ↦ ?_⟩
  let η (ζ : ℂ) (x : M) := f ((ζ : OnePoint ℂ),x)
  have hF : (fun x ↦ blockSeedHamiltonian n η d z x (S.first z)) = fun _ ↦ 0 := by
    funext x
    rw [hf z hz x]
    simp only [K,smul_apply,sourceTransverseCovector_longitudinal,smul_zero]
  have hI : (fun x ↦ blockSeedHamiltonian n η d z x (Complex.I * S.first z)) = G z := by
    funext x
    rw [hf z hz x]
    simp only [K,smul_apply,sourceTransverseCovector_transverse (S.first_ne_zero_of_valid hS hz),
      smul_eq_mul,mul_one]
  unfold polygonBlockSeedAction
  change frame z (Q.complexStructure z (u z) (σ.hamiltonianVectorField _ (u z)) -
    σ.hamiltonianVectorField _ (u z)) = _
  rw [hF,hI,σ.hamiltonianVectorField_const 0]
  simp

end JainFirst.NativeInterface.V2

