module

public import JainFirst.Floer.ConsecutiveBlockBodyFloerGeometry
public import JainFirst.Floer.AffineSelectedEndData
public import JainFirst.Floer.ConsecutiveBlockPlateaus
import all JainFirst.Floer.ConsecutiveBlockPlateaus
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.StableMarkedRigidity
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.Data
import all JainFirst.Floer.Disc
import all JainFirst.DiscBoundaryExpansionEmbedding

/-! Exact end, marked-coordinate and brane-boundary constraints for the selected body profile. -/

open Bundle Complex Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M} {J₀ : SmoothAlmostComplexStructure I M}
  (P : O → O → StripData form) (h₀ : form.Compatible J₀) (J : ℂ → SmoothAlmostComplexStructure I M)
  (hJ : ∀ q, form.Compatible (J q))
  (hJs : ContMDiff (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
    (fun p : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 ((J p.1).toEndomorphism p.2)))
  (D : FloerGeometry (form := form) L)

local notation "F" => blockBodyFloerGeometry P h₀ J hJ hJs D

/-- The compatible profile is exactly equivariant in every marked representative. -/
theorem blockBodyStructure_marked {n : ℕ} (hn : 2 ≤ n) (X : Fin (n+1) → O) (d e : PolygonDomain n)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    {z : ℂ} (hz : z ∈ d.surface) :
    blockBodyStructure P X h₀ J hJ e (f.toFun z) = blockBodyStructure P X h₀ J hJ d z := by
  have he := d.mapsTo_surface_of_punctures f hf hz
  obtain ⟨hNorm,hComp⟩ := stableNormalization_equivariant hn d e f hf
  have hPoint : (stableNormalizer hn e).toFun (f.toFun z) = (stableNormalizer hn d).toFun z := hComp hz.1
  rw [← blockBodyStructure_stableNormalizer P X h₀ J hJ e hn he,
    ← blockBodyStructure_stableNormalizer P X h₀ J hJ d hn hz,← hNorm,hPoint]

/-- The selected profile has the literal compatible pair on both kinds of full harmonic plateau. -/
theorem blockBodyFloerGeometry_structurePlateaus {n : ℕ} (hn : 2 ≤ n) (X : Fin (n+1) → O)
    (d : PolygonDomain n) :
    (harmonicAffineEndRadii d hn).StructurePlateaus ((F).polygonData n X d) (pathStripData P X) where
  input i {z} hz hCap := by
    rw [blockBodyFloerGeometry_structure P h₀ J hJ hJs D hn,
      blockBodyStructure_eq_neck P X h₀ J hJ d hz (ConsecutiveMarkBlock.singleton i)
        (blockMask_one_on_harmonicInput d hn i hz hCap)]
    simp only [blockPairData,pathStripData,Fin.cases_succ,ConsecutiveMarkBlock.singleton_first,
      ConsecutiveMarkBlock.singleton_last]
  output {z} hz hExt := by
    let h := Nat.le_trans (show (1 : ℕ) ≤ 2 from by decide) hn
    rw [blockBodyFloerGeometry_structure P h₀ J hJ hJs D hn,
      blockBodyStructure_eq_neck P X h₀ J hJ d hz (ConsecutiveMarkBlock.entire h)
        (blockMask_one_on_harmonicOutput d hn hz hExt)]
    have h0 : (⟨0,h⟩ : Fin n).castSucc = (0 : Fin (n+1)) := Fin.ext rfl
    simp only [blockPairData,pathStripData,Fin.cases_zero,ConsecutiveMarkBlock.entire_last_succ,
      ConsecutiveMarkBlock.entire_first,h0]

private theorem blockBodyFloerGeometry_stripDataAtEnd {n : ℕ} (X : Fin (n+1) → O) :
    (F).stripDataAtEnd X = D.stripDataAtEnd X := by
  let endData (Q : O → O → StripData form) : Fin (n+1) → StripData form :=
    Fin.cases (Q (X 0) (X (Fin.last n))) (fun i ↦ Q (X i.castSucc) (X i.succ))
  exact congrArg endData (blockBodyFloerGeometry_pairData P h₀ J hJ hJs D)

set_option maxHeartbeats 1800000 in
theorem blockBodyFloerGeometry_matchesEnds (hD : D.MatchesEnds) (hPair : D.pairData = P)
    (hChart : ∀ n (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n) (i : Fin (n+1)) p,
      p ∈ endHalfStrip (decide (i = 0)) →
      ((D.polygonData n X d).endChart i).toFun p = ((harmonicAffineEndRadii d hn).chart i).toFun p) :
    (F).MatchesEnds := by
  intro n X d i
  dsimp only
  intro p hp x
  have h := hD n X d i p hp x
  rw [blockBodyFloerGeometry_stripDataAtEnd,blockBodyFloerGeometry_chart]
  refine ⟨?_,?_⟩
  · simpa only [blockBodyFloerGeometry_real,blockBodyFloerGeometry_imag] using h.1
  · by_cases hn : 2 ≤ n
    · rw [hChart n hn X d i p hp]
      have hS := (harmonicAffineEndRadii d hn).structurePlateaus_matches_chart ((F).polygonData n X d)
        (pathStripData P X) (blockBodyFloerGeometry_structurePlateaus P h₀ J hJ hJs D hn X d) i hp
      rw [hS,UnaryStrip.freezeSmooth_endomorphism,FloerGeometry.stripDataAtEnd,hPair,pathStripData]
    · rw [blockBodyFloerGeometry_small P h₀ J hJ hJs D (not_le.mp hn) X d]
      exact h.2

theorem blockBodyFloerGeometry_zeroBoundaryPerturbation (hD : D.ZeroBoundaryPerturbation) :
    (F).ZeroBoundaryPerturbation := by
  intro n X d i z hz x
  dsimp only
  rw [blockBodyFloerGeometry_real,blockBodyFloerGeometry_imag]
  exact hD n X d i z hz x

theorem blockBodyFloerGeometry_positiveAutEquivariance (hD : Floer.V2.PositiveAutEquivariance D) :
    Floer.V2.PositiveAutEquivariance (F) := by
  intro n X d e f hf z hz x
  have h := hD n X d e f hf z hz x
  refine ⟨?_,?_⟩
  · simpa only [blockBodyFloerGeometry_real,blockBodyFloerGeometry_imag] using h.1
  · by_cases hn : 2 ≤ n+1
    · rw [blockBodyFloerGeometry_structure P h₀ J hJ hJs D hn,
        blockBodyFloerGeometry_structure P h₀ J hJ hJs D hn]
      have hzS : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
      rw [blockBodyStructure_marked P h₀ J hJ hn X d e f hf hzS]
    · rw [blockBodyFloerGeometry_small P h₀ J hJ hJs D (not_le.mp hn) X d,
        blockBodyFloerGeometry_small P h₀ J hJ hJs D (not_le.mp hn) X e]
      exact h.2

theorem blockBodyFloerGeometry_boundaryStructures (hD : BoundaryStructures D (fun _ ↦ J₀))
    (hP : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J₀) :
    BoundaryStructures (F) (fun _ ↦ J₀) := by
  refine ⟨by simpa only [blockBodyFloerGeometry_pairData] using hD.1,
    by simpa only [blockBodyFloerGeometry_pairData] using hD.2.1, ?_⟩
  intro n X d i z hz
  by_cases hn : 2 ≤ n
  · have hzS := d.side_subset_surface i hz
    have hzB : z ∈ discBoundary := by
      obtain ⟨θ,_,rfl⟩ := hz
      exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
    rw [blockBodyFloerGeometry_structure P h₀ J hJ hJs D hn]
    exact blockBodyStructure_boundary P X h₀ J hJ d hP hzS hzB
  · rw [blockBodyFloerGeometry_small P h₀ J hJ hJs D (not_le.mp hn) X d]
    exact hD.2.2 n X d i z hz

end JainFirst.NativeInterface.V2

