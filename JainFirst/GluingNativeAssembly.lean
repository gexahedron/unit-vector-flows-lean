module

public import JainFirst.GluingNativeResidual
public import JainFirst.GluingNativeRegularity
public import JainFirst.GluingNativeSlices
public import JainFirst.Floer.Strip
import all JainFirst.Floer.Strip
import all JainFirst.StripGluingEquation
import all JainFirst.GluingNativeResidual
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Native strip realization of a corrected coordinate solution

A smooth solution in a genuine chart gives a native `Floer.Strip` once its compact
square, chord edges, and pinned weighted derivative reading are supplied. Smoothness,
the native equation, and finite geometric energy are proved, rather than included as
fields of a gluing package. The second theorem starts with a completed equation zero
and uses the proved weak bootstrap.

The compact-square construction and a uniformly controlled family of chart targets
are explicit application inputs. This file does not assert a global chart covering
arbitrary native broken strips.
-/

public noncomputable section

open Function Filter MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ContDiff Manifold ENNReal NNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "Q" => 𝓘(ℝ, V)
local notation "S" => Set.prod (Set.univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "O" => Set.prod (Set.univ : Set ℝ) (Ioo (0 : ℝ) 1)

/-- The almost complex family of native strip data, in unbundled tangent notation. -/
def nativeStripJ {form : SmoothTwoForm I M} (D : Floer.StripData form)
    (z : ℝ × ℝ) (x : M) : AlmostComplexStructure (TangentSpace I x) :=
  D.complexStructure.almostComplexStructureAt (z.2, x)

/-- The Hamiltonian of native strip data as a family on the strip source. -/
def nativeStripH {form : SmoothTwoForm I M} (D : Floer.StripData form)
    (z : ℝ × ℝ) (x : M) : ℝ := D.hamiltonian (z.2, x)

omit [FiniteDimensional ℝ E] in
/-- A native strip is determined by its compactified map; the other fields are proofs. -/
theorem nativeStrip_eq_of_map_eq {form : SmoothTwoForm I M} {D : Floer.StripData form}
    {L₀ L₁ : Set M} {input output : Floer.HamiltonianChord D L₀ L₁}
    {u v : Floer.Strip D input output} (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
/-- Tameness in native strip data implies nondegeneracy of the actual two-form. -/
theorem nativeStripData_isNondegenerate {form : SmoothTwoForm I M}
    (D : Floer.StripData form) : form.IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro x v hv
  by_contra hne
  have ht := D.tame 0 x v hne
  rw [hv] at ht
  exact lt_irrefl _ ht

/-- The actual geometric energy density of a `C¹` native map is measurable. Joint
Hamiltonian regularity and nondegeneracy are derived from the native strip data. -/
theorem aestronglyMeasurable_nativeStripEnergy {form : SmoothTwoForm I M}
    (D : Floer.StripData form) {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 1 u O) :
    AEStronglyMeasurable
      (form.floerEnergyDensity (fun _ _ ↦ 0) (nativeStripH D) u) (volume.restrict O) := by
  have hσ := nativeStripData_isNondegenerate D
  have htime : ContMDiff (P) 𝓘(ℝ) 1 (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  have ht : ContMDiff ((P).prod I) ((𝓘(ℝ)).prod I) 1
      (fun q : (ℝ × ℝ) × M ↦ (q.1.2, q.2)) :=
    (htime.comp contMDiff_fst).prodMk contMDiff_snd
  have hH : ContMDiff ((P).prod I) 𝓘(ℝ) 1 (uncurry (nativeStripH D)) :=
    (D.hamiltonian.contMDiff.of_le (by simp)).comp ht
  have hzeroH : ContMDiff ((P).prod I) 𝓘(ℝ) 1
      (uncurry (fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ))) := contMDiff_const
  have hXs := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp)
    (by simpa using hzeroH)
  have hXt := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp)
    (by simpa using hH)
  exact (form.continuousOn_floerEnergyDensity (isOpen_univ.prod isOpen_Ioo) hu
    hXs.continuous.continuousOn hXt.continuous.continuousOn).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioo)

omit [FiniteDimensional ℝ V] in
/-- Realize a coordinate solution as an actual native strip with the specified compact
square. Its native equation, smoothness, and finite energy are conclusions. -/
theorem exists_nativeStrip_of_coordinateSolution
    {form : SmoothTwoForm I M} (D : Floer.StripData form) {L₀ L₁ : Set M}
    (input output : Floer.HamiltonianChord D L₀ L₁)
    (ψ : PartialDiffeomorph I Q M V ∞) (v : ℝ × ℝ → V)
    (hv : ContDiffOn ℝ ∞ v S) (htarget : MapsTo v S ψ.target)
    (hzero : ∀ z ∈ O, coordinateOperator (nativeChartA ψ (nativeStripJ D))
      (nativeChartG ψ (nativeStripJ D) form (fun _ _ ↦ 0) (nativeStripH D)) v z = 0)
    (m : C(Floer.ChordInterval × Floer.ChordInterval, M))
    (hm : ∀ z ∈ S, Floer.stripMap m z = ψ.symm (v z))
    (hmout : ∀ t, m (Floer.chordStart, t) = output.val t)
    (hmin : ∀ t, m (Floer.chordFinish, t) = input.val t)
    (hmlower : ∀ s, m (s, Floer.chordStart) ∈ L₀)
    (hmupper : ∀ s, m (s, Floer.chordFinish) ∈ L₁)
    {δ B C : ℝ} (hδ : 0 < δ)
    (hβ : ∀ z ∈ O, ‖boundaryChartForm form ψ (v z)‖ ≤ B)
    (hA : ∀ z ∈ O, ‖nativeChartA ψ (nativeStripJ D) z (v z)‖ ≤ C)
    (hf : MemLp (fun z ↦ Floer.V4.sobolevEndMultiplier δ z •
      nativeChartPerturbedDerivative ψ form (fun _ _ ↦ 0) (nativeStripH D)
        (Floer.stripMap m) z (1, 0)) 4 (volume.restrict O)) :
    ∃ u : Floer.Strip D input output, u.map = m := by
  have hO : IsOpen (O : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hOS : (O : Set (ℝ × ℝ)) ⊆ S := prod_mono subset_rfl Ioo_subset_Icc_self
  have hclosed : Floer.closedStrip = S := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hopen : Floer.openStrip = O := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hmap : MapsTo (Floer.stripMap m) S ψ.source := by
    intro z hz
    rw [hm z hz]
    exact ψ.map_target (htarget hz)
  have hsmooth : ContMDiffOn P I ∞ (Floer.stripMap m) S :=
    (contMDiffOn_nativeChart_symm ψ hv htarget).congr hm
  have he := aestronglyMeasurable_nativeStripEnergy D
    ((hsmooth.of_le (by simp)).mono hOS)
  have hcoord : EqOn (ψ ∘ Floer.stripMap m) v S := by
    intro z hz
    change ψ (Floer.stripMap m z) = v z
    rw [hm z hz]
    exact ψ.right_inv (htarget hz)
  have hn : ∀ z ∈ O, nativeResidual form (nativeStripJ D)
      (fun _ _ ↦ 0) (nativeStripH D) (Floer.stripMap m) z = 0 := by
    intro z hz
    have hd := ((hsmooth.mono hOS).contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt
      (by simp)
    apply (coordinateOperator_nativeChart_zero_iff ψ (nativeStripJ D) form
      (fun _ _ ↦ 0) (nativeStripH D) hd (hmap (hOS hz))).mp
    have heq : (ψ ∘ Floer.stripMap m) =ᶠ[𝓝 z] v :=
      Filter.eventually_of_mem (hO.mem_nhds hz) fun q hq ↦ hcoord (hOS hq)
    simpa only [coordinateOperator, heq.fderiv_eq, heq.self_of_nhds] using hzero z hz
  have henergy := integrable_floerEnergyDensity_of_pinned_chart ψ (nativeStripJ D) form
    (fun _ _ ↦ 0) (nativeStripH D) (Floer.stripMap m) hOS (hmap.mono_left hOS) hn hδ hf
    (B := B) (C := C)
    (fun z hz ↦ by
      have hc : ψ (Floer.stripMap m z) = v z := hcoord (hOS hz)
      rw [hc]
      exact hβ z hz)
    (fun z hz ↦ by
      have hc : ψ (Floer.stripMap m z) = v z := hcoord (hOS hz)
      rw [hc]
      exact hA z hz) hO.measurableSet he
  refine ⟨{
    map := m
    atOutput := hmout
    atInput := hmin
    atLower := hmlower
    atUpper := hmupper
    smooth := by simpa only [hclosed] using hsmooth
    equation := ?_
    finiteEnergy := ?_ }, rfl⟩
  · intro z hz
    have h := hn z ⟨mem_univ _, hz⟩
    have hJ (v : TangentSpace I (Floer.stripMap m z)) :
        nativeStripJ D z (Floer.stripMap m z) v =
          D.complexStructure.tangentEndomorphism (z.2, Floer.stripMap m z) v := rfl
    have hH : nativeStripH D z = fun x ↦ D.hamiltonian (z.2, x) := rfl
    simp only [nativeResidual, SmoothTwoForm.perturbedMFDeriv_apply,
      SmoothTwoForm.hamiltonianVectorField_const, one_smul, zero_smul, sub_zero,
      Pi.zero_apply] at h
    rw [hJ, hH] at h
    simpa only [Floer.stripTimeDerivative] using h
  · have heq : Floer.stripDensity D m =
        form.floerEnergyDensity (fun _ _ ↦ 0) (nativeStripH D) (Floer.stripMap m) := by
      funext z
      simp only [SmoothTwoForm.floerEnergyDensity_def,
        SmoothTwoForm.perturbedMFDeriv_apply, SmoothTwoForm.hamiltonianVectorField_const,
        stdComplexLineReal_eq, stdComplexLineImag_eq, Pi.zero_apply, one_smul, zero_smul,
        sub_zero, Floer.stripDensity, Floer.stripTimeDerivative]
      rfl
    rw [heq, hopen]
    exact henergy

section Completed

variable {F₀ F₁ : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A zero of the actual completed strip equation gives a native strip. The chart
coefficient identities, compact square, and weighted reading are precise geometric
inputs; smoothness of the zero and its classical equation are derived. -/
theorem exists_nativeStrip_of_stripEquation_zero
    (hp : 2 < p) (hpt : p ≠ ⊤)
    {form : SmoothTwoForm I M} (D : Floer.StripData form) {L₀ L₁ : Set M}
    (input output : Floer.HamiltonianChord D L₀ L₁)
    (ψ : PartialDiffeomorph I Q M V ∞)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ ∞ w)
    (hA : ContDiff ℝ ∞ (uncurry A)) (hG : ContDiff ℝ ∞ (uncurry G))
    (hw₀ : ∀ s, w (s, 0) ∈ F₀) (hw₁ : ∀ s, w (s, 1) ∈ F₁)
    (R₀ R₁ : V ≃ₗᵢ[ℝ] V) (hR₀ : Involutive R₀) (hR₁ : Involutive R₁)
    (hfix₀ : ∀ y ∈ F₀, R₀ y = y) (hfix₁ : ∀ y ∈ F₁, R₁ y = y)
    (hadapted₀ : ∀ s y, y ∈ F₀ → ∀ v, R₀ (A (s, 0) y v) = -A (s, 0) y (R₀ v))
    (hadapted₁ : ∀ s y, y ∈ F₁ → ∀ v, R₁ (A (s, 1) y v) = -A (s, 1) y (R₁ v))
    {B C : ℝ} {K L : ℝ≥0} (hB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hC : ∀ z y, ‖A z y‖ ≤ C) (hAL : ∀ z, LipschitzWith K (A z))
    (hGL : ∀ z, LipschitzWith L (G z))
    (residual : StripEquationLp (V := V) p)
    (hresidual : residual =ᵐ[stripMeasure] coordinateOperator A G w)
    (x : Sobolev.W1p F₀ F₁ p)
    (hx : stripEquation A G w (fun z ↦ fderiv ℝ w z (0, 1)) residual x = 0)
    (htarget : MapsTo (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) S ψ.target)
    (hcoeff : ∀ z ∈ S, let y := w z + planeRepresentativeL F₀ F₁ p x z;
      A z y = nativeChartA ψ (nativeStripJ D) z y ∧
        G z y = nativeChartG ψ (nativeStripJ D) form
          (fun _ _ ↦ 0) (nativeStripH D) z y)
    (m : C(Floer.ChordInterval × Floer.ChordInterval, M))
    (hm : ∀ z ∈ S, Floer.stripMap m z =
      ψ.symm (w z + planeRepresentativeL F₀ F₁ p x z))
    (hmout : ∀ t, m (Floer.chordStart, t) = output.val t)
    (hmin : ∀ t, m (Floer.chordFinish, t) = input.val t)
    (hmlower : ∀ s, m (s, Floer.chordStart) ∈ L₀)
    (hmupper : ∀ s, m (s, Floer.chordFinish) ∈ L₁)
    {δ Bω : ℝ} (hδ : 0 < δ)
    (hβ : ∀ z ∈ O, ‖boundaryChartForm form ψ
      (w z + planeRepresentativeL F₀ F₁ p x z)‖ ≤ Bω)
    (hf : MemLp (fun z ↦ Floer.V4.sobolevEndMultiplier δ z •
      nativeChartPerturbedDerivative ψ form (fun _ _ ↦ 0) (nativeStripH D)
        (Floer.stripMap m) z (1, 0)) 4 (volume.restrict O)) :
    ∃ u : Floer.Strip D input output, u.map = m := by
  have hb : AEStronglyMeasurable (fun z ↦ fderiv ℝ w z (0, 1)) stripMeasure :=
    ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  obtain ⟨_, hweak⟩ := stripEquation_zero_weakEquation hp hpt hA.continuous hG.continuous
    (hw.of_le (by simp)).contDiffOn hb hB hC hAL hGL residual hresidual x hx
  have hA2 : ∀ z ∈ S, let y := w z + planeRepresentativeL F₀ F₁ p x z;
      A z y * A z y = -1 := by
    intro z hz
    dsimp only
    rw [(hcoeff z hz).1]
    ext v
    exact nativeChartA_apply_apply ψ (nativeStripJ D) z (htarget hz) v
  have hreg := contDiffOn_realStrip_of_weakEquation hp hpt hw hA hG
    F₀.isClosed_of_finiteDimensional F₁.isClosed_of_finiteDimensional hw₀ hw₁
    R₀ R₁ hR₀ hR₁ hfix₀ hfix₁ hadapted₀ hadapted₁ x hA2 hweak
  have hz := coordinateOperator_eq_zero_of_weakEquation hp hpt
    (hw.of_le (by simp)).contDiffOn hA.continuous hG.continuous x
    ((hreg.of_le (by simp)).mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hweak
  have hzeroNative : ∀ z ∈ O,
      coordinateOperator (nativeChartA ψ (nativeStripJ D))
        (nativeChartG ψ (nativeStripJ D) form (fun _ _ ↦ 0) (nativeStripH D))
        (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) z = 0 := by
    intro z hzo
    have hzs : z ∈ S := ⟨hzo.1, Ioo_subset_Icc_self hzo.2⟩
    simpa only [coordinateOperator, (hcoeff z hzs).1, (hcoeff z hzs).2] using hz z hzo
  have hboundNative : ∀ z ∈ O, ‖nativeChartA ψ (nativeStripJ D) z
      (w z + planeRepresentativeL F₀ F₁ p x z)‖ ≤ C := by
    intro z hzo
    rw [← (hcoeff z ⟨hzo.1, Ioo_subset_Icc_self hzo.2⟩).1]
    exact hC z _
  exact exists_nativeStrip_of_coordinateSolution D input output ψ
    (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) hreg htarget
    hzeroNative m hm hmout hmin hmlower hmupper hδ hβ hboundNative hf

end Completed

end JainFirst.StripGluing
