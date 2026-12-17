module

public import JainFirst.Floer.ConsecutiveBlockStructures
public import JainFirst.Floer.ConsecutiveBlockPlateaus
public import JainFirst.Floer.AffineStructurePlateaus
import all JainFirst.Floer.HarmonicPreparedSmoothDomain
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.UnaryStripPerturbations

/-! The common stable polygon selection for the block coefficients and harmonic end charts. -/

open Bundle Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n : ℕ} (P : O → O → StripData form) (X : Fin (n + 1) → O)
  (h₀ : form.Compatible J₀) (d : PolygonDomain n) (hn : 2 ≤ n)

local notation "R" => harmonicAffineEndRadii d hn
local notation "h₁" => Nat.le_trans (show (1 : ℕ) ≤ 2 from by decide) hn

private abbrev constantSource (p : ℂ × M) : (Fin 0 → ℝ) × ℂ × M := (0,p)

omit [FiniteDimensional ℝ E] in
private theorem blockForm_fixed_smooth (v : ℂ) :
    ContMDiffOn (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ blockHamiltonianForm P X d p.1 p.2 v) (d.surface ×ˢ univ) := by
  simp only [blockHamiltonianForm, sum_apply, smul_apply, smul_eq_mul]
  apply contMDiffOn_finsetSum
  intro B _
  have hMask : ContDiffOn ℝ ∞ (fun z ↦ blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z))
      d.surface := by
    intro z hz
    have hW := contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℂ ↦ d)
      (z := id) contDiffAt_const contDiffAt_id hz
    exact ((blockMask_contDiffAt B (p := (finiteCoordinate d, outputHalfPlaneCoordinate d z))
      (coordinate_strictMono d) (outputHalfPlaneCoordinate_ne_mark d hz B.first)).comp z
      (contDiffAt_const.prodMk hW)).contDiffWithinAt
  have hP : MapsTo (Prod.fst : ℂ × M → ℂ) (d.surface ×ˢ univ) d.surface := fun _ hp ↦ hp.1
  exact (hMask.contMDiffOn.comp contMDiffOn_fst hP).mul
    (AffineEndRadii.neckCovector_smooth (d := d) (blockPairData P X B) B.first v)

private theorem blockJ_fixed_smooth :
    ContMDiffOn (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((blockStructure P X h₀ d p.1).toEndomorphism p.2)) (d.surface ×ˢ univ) :=
  (blockStructure_family_smooth P X h₀ (d := fun _ : Fin 0 → ℝ ↦ d) isOpen_univ
    contDiffOn_const).comp (contMDiffOn_const.prodMk contMDiffOn_id :
      ContMDiffOn (𝓘(ℝ,ℂ).prod I) (𝓘(ℝ,Fin 0 → ℝ).prod (𝓘(ℝ,ℂ).prod I)) ∞
        constantSource (d.surface ×ˢ univ)) (fun _ hp ↦ ⟨mem_univ _, hp.1⟩)

/-- The actual stable polygon data with both block coefficients and the selected harmonic ends. -/
def blockPolygonData : PolygonData d form where
  hamiltonianReal z x := blockHamiltonianForm P X d z x 1
  hamiltonianImag z x := blockHamiltonianForm P X d z x Complex.I
  smoothReal := blockForm_fixed_smooth P X d 1
  smoothImag := blockForm_fixed_smooth P X d Complex.I
  complexStructure := blockStructure P X h₀ d
  smoothStructure := blockJ_fixed_smooth P X h₀ d
  compatible z _ := blockStructure_compatible P X h₀ d z
  endChart := (R).chart
  separatedEnds := (R).chart_separated

local notation "Q" => blockPolygonData P X h₀ d hn

@[simp] theorem blockPolygonData_chart (i : Fin (n + 1)) : (Q).endChart i = (R).chart i := by
  simp only [blockPolygonData]

@[simp] theorem blockPolygonData_structure (z : ℂ) :
    (Q).complexStructure z = blockStructure P X h₀ d z := by
  simp only [blockPolygonData]

@[simp] theorem blockPolygonData_real (z : ℂ) (x : M) :
    (Q).hamiltonianReal z x = blockHamiltonianForm P X d z x 1 := by
  simp only [blockPolygonData]

@[simp] theorem blockPolygonData_imag (z : ℂ) (x : M) :
    (Q).hamiltonianImag z x = blockHamiltonianForm P X d z x Complex.I := by
  simp only [blockPolygonData]

theorem blockPolygonData_form (z : ℂ) (x : M) :
    (Q).hamiltonianForm z x = blockHamiltonianForm P X d z x := by
  ext v
  let B := blockHamiltonianForm P X d z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * B 1 + v.im * B Complex.I = B v
  calc
    _ = B (v.re • (1 : ℂ) + v.im • Complex.I) := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg B hv

theorem blockPolygonData_zeroBoundary {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) (x : M) :
    (Q).hamiltonianForm z x (Complex.I * z) = 0 := by
  rw [blockPolygonData_form]
  exact blockHamiltonianForm_zeroBoundary P X d hz hb x

theorem blockPolygonData_boundary
    (hP : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J₀)
    {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) : (Q).complexStructure z = J₀ :=
  blockStructure_boundary P X h₀ hP d hz hb

/-- The two full harmonic Hamiltonian plateaus of the one selected datum. -/
theorem blockPolygonData_hamiltonianPlateaus : (R).HamiltonianPlateaus Q (pathStripData P X) :=
  blockHamiltonianForm_harmonicPlateaus d hn P X Q (fun z _ x ↦ blockPolygonData_form P X h₀ d hn z x)
    (fun _ hz _ _ hCB ↦ blockMask_eq_zero_of_ne_active (coordinate_strictMono d)
      (fun i ↦ outputHalfPlaneCoordinate_ne_mark d hz i) hCB.symm)

/-- The same datum has the prescribed compatible pair structures everywhere on those plateaus. -/
theorem blockPolygonData_structurePlateaus : (R).StructurePlateaus Q (pathStripData P X) where
  input i {z} hz hCap := by
    rw [blockPolygonData_structure, blockStructure_eq_neck P X h₀ d hz (ConsecutiveMarkBlock.singleton i)
      (blockMask_one_on_harmonicInput d hn i hz hCap)]
    simp only [blockPairData, pathStripData, Fin.cases_succ, ConsecutiveMarkBlock.singleton_first,
      ConsecutiveMarkBlock.singleton_last]
  output {z} hz hExt := by
    rw [blockPolygonData_structure, blockStructure_eq_neck P X h₀ d hz (ConsecutiveMarkBlock.entire h₁)
      (blockMask_one_on_harmonicOutput d hn hz hExt)]
    have h0 : (⟨0,h₁⟩ : Fin n).castSucc = (0 : Fin (n + 1)) := Fin.ext rfl
    simp only [blockPairData, pathStripData, Fin.cases_zero, ConsecutiveMarkBlock.entire_last_succ,
      ConsecutiveMarkBlock.entire_first, h0]

/-- Both actual fields match their labelled pair on the entire chosen closed half-strip. -/
theorem blockPolygonData_matchesEnds (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let A := (Q).endChart i
    let pair := (pathStripData P X) i
    (∀ v : ℝ × ℝ, (Q).hamiltonianForm (A.toFun p) x
      (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) p v) = v.2 * pair.hamiltonian (p.2,x)) ∧
    ((Q).complexStructure (A.toFun p)).toEndomorphism x = pair.complexStructure.tangentEndomorphism (p.2,x) := by
  simp only [blockPolygonData_chart]
  have hK := blockPolygonData_hamiltonianPlateaus P X h₀ d hn
  have hJ := blockPolygonData_structurePlateaus P X h₀ d hn
  refine ⟨fun v ↦ (R).hamiltonianPlateaus_matches_chart Q (pathStripData P X) hK i hp x v, ?_⟩
  have hz := ((R).chart i).mapsTo_surface hp
  have ht := (R).time_on_chart i hp.2
  have he : (Q).complexStructure (((R).chart i).toFun p) = (pathStripData P X i).complexStructure.freezeSmooth p.2 := by
    cases i using Fin.cases with
    | zero =>
      have hE : (R).output ≤ ‖outputHalfPlaneCoordinate d (((R).chart 0).toFun p) - (affineOutputAnchor d h₁ : ℂ)‖ := by
        rw [(R).chart_apply 0 hp.2]
        exact (R).output_displacement hp
      change affineNeckTime d (⟨0,h₁⟩ : Fin n) (((R).chart 0).toFun p) = p.2 at ht
      rw [hJ.output hz hE, ht]
    | succ j =>
      have hE : ‖outputHalfPlaneCoordinate d (((R).chart j.succ).toFun p) - (finiteCoordinate d j : ℂ)‖ ≤ (R).input j := by
        rw [(R).chart_apply j.succ hp.2]
        exact (R).input_displacement j (by simpa only [j.succ_ne_zero, decide_false] using hp)
      change affineNeckTime d j (((R).chart j.succ).toFun p) = p.2 at ht
      rw [hJ.input j hz hE, ht]
  rw [he, freezeSmooth_endomorphism]

/-- The selected harmonic end charts are smooth in any stable angle family. -/
theorem blockPolygonData_chart_family_contDiffOn {m : ℕ} {d : (Fin m → ℝ) → PolygonDomain n}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U)
    (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun w : (Fin m → ℝ) × (ℝ × ℝ) ↦ ((blockPolygonData P X h₀ (d w.1) hn).endChart i).toFun w.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  simpa only [blockPolygonData_chart] using harmonicChart_contDiffOn hn hU hd i

end JainFirst.NativeInterface.V2

