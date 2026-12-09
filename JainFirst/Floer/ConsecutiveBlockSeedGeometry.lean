module

public import JainFirst.Floer.ConsecutiveBlockSeedPlateaus
public import JainFirst.Floer.ConsecutiveBlockCoreCoordinates
public import JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
public import JainFirst.Floer.Cards.BookkeepingPerturbation
import all JainFirst.Floer.Cards.BookkeepingPerturbation
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! Install a source-isolatable arity seed in the stable polygon data of the selected geometry. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

variable (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 v))

set_option maxHeartbeats 1200000 in
include hη in
theorem blockSeedHamiltonian_smooth {n : ℕ} (d : PolygonDomain n) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ blockSeedHamiltonian r η d p.1 p.2 v)
      (d.surface ×ˢ univ) := by
  let P := 𝓘(ℝ,ℂ).prod I
  let S := d.surface ×ˢ (univ : Set M)
  let read (z : ℂ) := (finiteCoordinate d,outputHalfPlaneCoordinate d z)
  have hRead {z : ℂ} (hz : z ∈ d.surface) : ContDiffAt ℝ ∞ read z :=
    contDiffAt_const.prodMk (contDiffAt_outputHalfPlaneCoordinate
      (d := fun _ : ℂ ↦ d) (z := id) contDiffAt_const contDiffAt_id hz)
  have hPr : ContMDiff P 𝓘(ℝ,ℂ) ∞ (Prod.fst : ℂ × M → ℂ) := contMDiff_fst
  have hFree : ContMDiffOn P 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ blockFreeWeight (read p.1).1 (read p.1).2) S := by
    intro p hp
    have h := (blockFreeWeight_contDiffAt (p := read p.1) (coordinate_strictMono d)
      (outputHalfPlaneCoordinate_ne_mark d hp.1)).comp p.1 (hRead hp.1)
    exact (h.contMDiffAt.comp p hPr.contMDiffAt).contMDiffWithinAt
  simp only [blockSeedHamiltonian,sum_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  apply hFree.mul
  apply contMDiffOn_finsetSum
  intro B _ p hp
  let g (q : ℝ × ℂ) := blockCoreDomainCoordinate d B q.2
  have hXi := blockCoreDomainCoordinate_contDiffAt d B hp.1
  have hs : ContDiffAt ℝ ∞ (Prod.snd : ℝ × ℂ → ℂ) (0,p.1) := contDiffAt_snd
  have hg : ContDiffAt ℝ ∞ g (0,p.1) :=
    ContDiffAt.comp (0,p.1) (g := blockCoreDomainCoordinate d B) (f := Prod.snd) hXi hs
  let j (p : ℂ × M) : (ℝ × ℂ) × M := ((0,p.1),p.2)
  have hzero : ContMDiff P 𝓘(ℝ) ∞ (fun _ : ℂ × M ↦ (0 : ℝ)) := contMDiff_const
  have hj : ContMDiff P (𝓘(ℝ,ℝ × ℂ).prod I) ∞ j :=
    (hzero.prodMk_space hPr).prodMk contMDiff_snd
  have hPull := (coreSourceCovector_contMDiffAt η hη hg p.2 v).comp p hj.contMDiffAt
  have hSeed : ContDiffAt ℝ ∞ (fun _ : ℂ ↦ blockSeedSelector r (finiteCoordinate d) B) p.1 := contDiffAt_const
  have hExterior := (blockExteriorWeight_contDiffAt B (p := read p.1) (coordinate_strictMono d)).comp
    p.1 (hRead hp.1)
  have hBump := blockCoreBump_contDiff.contDiffAt.comp p.1 hXi
  exact ((((hSeed.mul hExterior).mul hBump).contMDiffAt.comp p hPr.contMDiffAt).mul hPull).contMDiffWithinAt

variable [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}

/-- Add the new covector by replacing exactly the two coordinate coefficients. -/
def blockSeedPolygonData {n : ℕ} {d : PolygonDomain n} (D : PolygonData d form) : PolygonData d form :=
  D.withHamiltonian (fun z x ↦ D.hamiltonianReal z x + blockSeedHamiltonian r η d z x 1)
    (fun z x ↦ D.hamiltonianImag z x + blockSeedHamiltonian r η d z x Complex.I)
    (D.smoothReal.add (blockSeedHamiltonian_smooth r η hη d 1))
    (D.smoothImag.add (blockSeedHamiltonian_smooth r η hη d Complex.I))

theorem blockSeedPolygonData_form {n : ℕ} {d : PolygonDomain n} (D : PolygonData d form) (z : ℂ) (x : M) :
    (blockSeedPolygonData r η hη D).hamiltonianForm z x = D.hamiltonianForm z x + blockSeedHamiltonian r η d z x := by
  ext v
  let K := blockSeedHamiltonian r η d z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hK : K v = v.re * K 1 + v.im * K Complex.I := by
    calc
      _ = K (v.re • (1 : ℂ) + v.im • Complex.I) := congrArg K hv.symm
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp only [add_apply,PolygonData.hamiltonianForm_apply,blockSeedPolygonData,
    PolygonData.withHamiltonian]
  change v.re * (D.hamiltonianReal z x + K 1) + v.im * (D.hamiltonianImag z x + K Complex.I) =
    (v.re * D.hamiltonianReal z x + v.im * D.hamiltonianImag z x) + K v
  rw [hK]
  ring

/-- The stable variation retains the actual pairs, lower arities, end charts and expansions. -/
def blockSeedFloerGeometry (D : FloerGeometry (form := form) L) : FloerGeometry (form := form) L where
  pairData := D.pairData
  polygonData n X d := if 2 ≤ n then blockSeedPolygonData r η hη (D.polygonData n X d) else D.polygonData n X d
  expand n X d := by
    split
    · exact (D.expand n X d).withHamiltonian _ _ _ _
    · exact D.expand n X d
  degree := D.degree

theorem blockSeedFloerGeometry_pairData (D : FloerGeometry (form := form) L) :
    (blockSeedFloerGeometry r η hη D).pairData = D.pairData := by
  simp only [blockSeedFloerGeometry]

theorem blockSeedFloerGeometry_small (D : FloerGeometry (form := form) L) {n : ℕ}
    (h : n < 2) (X : Fin (n+1) → O) (d : PolygonDomain n) :
    (blockSeedFloerGeometry r η hη D).polygonData n X d = D.polygonData n X d := by
  simp only [blockSeedFloerGeometry,ite_eq_right (not_le.mpr h)]

theorem blockSeedFloerGeometry_stable_form (D : FloerGeometry (form := form) L) {n : ℕ}
    (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n) (z : ℂ) (x : M) :
    ((blockSeedFloerGeometry r η hη D).polygonData n X d).hamiltonianForm z x =
      (D.polygonData n X d).hamiltonianForm z x + blockSeedHamiltonian r η d z x := by
  simp only [blockSeedFloerGeometry,ite_eq_left hn,blockSeedPolygonData_form]

theorem blockSeedFloerGeometry_structure (D : FloerGeometry (form := form) L) {n : ℕ}
    (X : Fin (n+1) → O) (d : PolygonDomain n) :
    ((blockSeedFloerGeometry r η hη D).polygonData n X d).complexStructure =
      (D.polygonData n X d).complexStructure := by
  by_cases h : 2 ≤ n
  · simp only [blockSeedFloerGeometry,ite_eq_left h,blockSeedPolygonData,PolygonData.withHamiltonian]
  · simp only [blockSeedFloerGeometry,ite_eq_right h]

theorem blockSeedFloerGeometry_chart (D : FloerGeometry (form := form) L) {n : ℕ}
    (X : Fin (n+1) → O) (d : PolygonDomain n) (i : Fin (n+1)) :
    ((blockSeedFloerGeometry r η hη D).polygonData n X d).endChart i = (D.polygonData n X d).endChart i := by
  by_cases h : 2 ≤ n
  · simp only [blockSeedFloerGeometry,ite_eq_left h,blockSeedPolygonData,PolygonData.withHamiltonian]
  · simp only [blockSeedFloerGeometry,ite_eq_right h]

/-- All literal input and output Hamiltonian plateaus of the selected data survive the seed. -/
theorem blockSeedFloerGeometry_hamiltonianPlateaus (D : FloerGeometry (form := form) L) {n : ℕ}
    (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n) (pair : Fin (n+1) → StripData form)
    (hD : (harmonicAffineEndRadii d hn).HamiltonianPlateaus (D.polygonData n X d) pair) :
    (harmonicAffineEndRadii d hn).HamiltonianPlateaus ((blockSeedFloerGeometry r η hη D).polygonData n X d) pair :=
  hamiltonianPlateaus_of_add_seed d hn r η (D.polygonData n X d) _ pair hD
    (fun z _ x ↦ blockSeedFloerGeometry_stable_form r η hη D hn X d z x)

end JainFirst.NativeInterface.V2
