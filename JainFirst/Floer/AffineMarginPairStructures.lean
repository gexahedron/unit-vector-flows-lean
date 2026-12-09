module

public import JainFirst.Floer.AffinePreparedPairStructures
public import JainFirst.Floer.AffineMarginHamiltonianFamily
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.AffineMarginHamiltonianFamily
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceMargin

/-! Compatible pair structures on the actual repaired affine splice at positive scales. -/

public noncomputable section

open Bundle Complex Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.UnaryStrip Floer.CayleyEnds

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ} (d : Domain p) (e : Domain c) (a : Fin p) {hp : 1 ≤ p} (hc : 1 ≤ c)
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

namespace AffineEndRadii

variable (C : AffineEndRadii e hc) (Q : Fin (c + 1) → StripData form)

private def pathsWithOutput (L : SmoothAlmostComplexStructure I M) (z : ℂ)
    (i : Fin (c + 1)) : SmoothAlmostComplexStructure I M :=
  Fin.cases L (fun j ↦ pairAt (d := e) (hn := hc) Q j.succ z) i

omit [FiniteDimensional ℝ E] in
private theorem pathsWithOutput_compatible (L : SmoothAlmostComplexStructure I M) (hL : form.Compatible L)
    (z : ℂ) (i : Fin (c + 1)) : form.Compatible (pathsWithOutput e hc Q L z i) := by
  cases i using Fin.cases with
  | zero => simpa only [pathsWithOutput, Fin.cases_zero] using hL
  | succ j => exact freeze_compatible (Q j.succ) _

private def blendWithOutput (h₀ : form.Compatible J₀) (L : SmoothAlmostComplexStructure I M)
    (hL : form.Compatible L) (z : ℂ) : SmoothAlmostComplexStructure I M :=
  compatibleStructureBlend h₀ (pathsWithOutput e hc Q L z) (pathsWithOutput_compatible e hc Q L hL z)
    (fun i ↦ C.structureWeight i z) (fun i ↦ C.structureWeight_nonneg i z) (C.structureWeight_sum z)

private theorem blendWithOutput_compatible (h₀ : form.Compatible J₀) (L : SmoothAlmostComplexStructure I M)
    (hL : form.Compatible L) (z : ℂ) : form.Compatible (blendWithOutput e hc C Q h₀ L hL z) := by
  unfold blendWithOutput
  apply compatibleStructureBlend_compatible

private theorem blendWithOutput_eq_output (h₀ : form.Compatible J₀) (L : SmoothAlmostComplexStructure I M)
    (hL : form.Compatible L) {z : ℂ} (hz : ∀ j, C.cap j z = 0) :
    blendWithOutput e hc C Q h₀ L hL z = L := by
  unfold blendWithOutput
  change compatibleStructureBlend _ _ _ _ _ _ = pathsWithOutput e hc Q L z 0
  refine compatibleStructureBlend_eq_single _ _ _ _ _ _ 0 ?_ ?_
  · simp [structureWeight, hz]
  · intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => simpa only [structureWeight, Fin.cases_succ] using hz j

private theorem blendWithOutput_eq_prepared (h₀ : form.Compatible J₀) (L : SmoothAlmostComplexStructure I M)
    (hL : form.Compatible L) {z : ℂ}
    (he : L = (Q 0).complexStructure.freezeSmooth (affineNeckTime e ⟨0, hc⟩ z)) :
    blendWithOutput e hc C Q h₀ L hL z = C.preparedStructure Q h₀ z := by
  apply SmoothAlmostComplexStructure.ext_almostComplexStructureAt
  intro x
  apply (h₀.compatibleAt x).eq_of_cayley_eq
    ((blendWithOutput_compatible e hc C Q h₀ L hL z).compatibleAt x).tames
    ((C.preparedStructure_compatible Q h₀ z).compatibleAt x).tames
  unfold blendWithOutput preparedStructure
  rw [compatibleStructureBlend_cayley, compatibleStructureBlend_cayley]
  apply Finset.sum_congr rfl
  intro i _
  cases i using Fin.cases with
  | zero => simp only [pathsWithOutput, Fin.cases_zero, he, pairAt, endReference]
  | succ j => rfl

end AffineEndRadii

variable (R : AffineEndRadii d hp) (C : AffineEndRadii e hc)
  (P : Fin (p + 1) → StripData form) (Q : Fin (c + 1) → StripData form) (h₀ : form.Compatible J₀)

/-- Interpolate the child input paths against the transported root structure using
the child cap weights. This is an actual compatible structure on the joined disc. -/
def marginSewnPairStructure (r : ℝ) (z : ℂ) : SmoothAlmostComplexStructure I M :=
  let L := R.preparedStructure P h₀ (marginRootInverse d (r, z))
  AffineEndRadii.blendWithOutput e hc C Q h₀ L (R.preparedStructure_compatible P h₀ _) (marginChildInverse d e a hc (r, z))

theorem marginSewnPairStructure_compatible (r : ℝ) (z : ℂ) :
    form.Compatible (marginSewnPairStructure d e a hc R C P Q h₀ r z) := by
  unfold marginSewnPairStructure
  apply AffineEndRadii.blendWithOutput_compatible

/-- On the entire actual root cut the structure is exactly the prescribed root structure. -/
theorem marginSewnPairStructure_root (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    (hC : ∀ j, 2 * C.input j ≤ childInputMargin d e a hc) {z : ℂ} (hz : z ∈ parentCutWithMargin d a r) :
    marginSewnPairStructure d e a hc R C P Q h₀ r ((outputFrame d).toFun z) =
      R.preparedStructure P h₀ z := by
  let G := outputFrame d
  let F := childGauge d e a hc r hr
  let y := G.toFun z
  have hy := parentCut_mapsTo d e a hc r hr hr' (parentCutWithMargin_subset d a r hr hz)
  have hx := mergedDomain_inv_mapsTo_child d e a hc r hr hr' hy
  have hcut : innerRadiusWithMargin d a r < ‖rootOffset d a r (F.toFun (F.invFun y))‖ := by
    rw [F.inverse.2 hy.1]
    exact hz.2
  have hcap (j : Fin c) : C.cap j (F.invFun y) = 0 :=
    C.cap_zero j ((hC j).trans (childInputMargin_lt_of_rootCut d e a hc r hr j hx hcut).le)
  change marginSewnPairStructure d e a hc R C P Q h₀ r y = _
  unfold marginSewnPairStructure
  dsimp only
  rw [marginChildInverse_eq d e a hc r hr hr' hy,
    AffineEndRadii.blendWithOutput_eq_output e hc C Q h₀ _ _ hcap]
  exact congrArg (R.preparedStructure P h₀) (G.inverse.1 hz.1.1)

/-- On the whole child cut the transported root structure is the common outgoing path.
The child cap interpolation then gives the full prepared child structure. -/
theorem marginSewnPairStructure_child (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    (hpair : Q 0 = P a.succ) (hR : outerRadius d a r + innerRadius d a r ≤ R.input a)
    {z : ℂ} (hz : z ∈ childCut d e a hc r hr) :
    marginSewnPairStructure d e a hc R C P Q h₀ r ((childGauge d e a hc r hr).toFun z) =
      C.preparedStructure Q h₀ z := by
  let F := childGauge d e a hc r hr
  let G := outputFrame d
  let y := F.toFun z
  have hy := childCut_mapsTo d e a hc r hr hr' hz
  have hcap : ‖outputHalfPlaneCoordinate d (G.invFun y) - (finiteCoordinate d a : ℂ)‖ ≤ R.input a :=
    (rootNodeCoordinate_lt_of_childCut d e a hc r hr hz).le.trans hR
  have htime : affineNeckTime d a (G.invFun y) = affineNeckTime e ⟨0, hc⟩ z :=
    affineRelativeChildGauge_neckTime d e a hc r hr (surface_subset_affineNeck e ⟨0, hc⟩ hz.1)
  have hRoot : R.preparedStructure P h₀ (marginRootInverse d (r, y)) =
      (Q 0).complexStructure.freezeSmooth (affineNeckTime e ⟨0, hc⟩ z) := by
    change R.preparedStructure P h₀ (G.invFun y) = _
    rw [R.preparedStructure_input P h₀ a hcap, htime, hpair]
  change marginSewnPairStructure d e a hc R C P Q h₀ r y = _
  unfold marginSewnPairStructure
  dsimp only
  rw [marginChildInverse_eq d e a hc r hr hr' hy, F.inverse.1 hz.1.1]
  exact AffineEndRadii.blendWithOutput_eq_prepared e hc C Q h₀ _ _ hRoot

/-- The actual compatible structures are jointly smooth in positive scale, source and target. -/
theorem marginSewnPairStructure_smooth :
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2.2 ((marginSewnPairStructure d e a hc R C P Q h₀ q.1 q.2.1).toEndomorphism q.2.2))
      {q | ∃ (hr : 0 < q.1) (hr' : q.1 < 1 / 4),
        q.2.1 ∈ (mergedDomain d e a hc q.1 hr (hr'.trans (by norm_num))).surface} := by
  let IN := 𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod I)
  let src : ℝ × ℂ × M → ℝ × ℂ := fun q ↦ (q.1, q.2.1)
  let tgt : ℝ × ℂ × M → M := fun q ↦ q.2.2
  let root : ℝ × ℂ × M → ℂ := marginRootInverse d ∘ src
  let child : ℝ × ℂ × M → ℂ := marginChildInverse d e a hc ∘ src
  let J (i : Fin (c + 1)) (q : ℝ × ℂ × M) :=
    AffineEndRadii.pathsWithOutput e hc Q (R.preparedStructure P h₀ (root q)) (child q) i
  intro q hq
  obtain ⟨hr, hr', hz⟩ := hq
  have hq₁ : q.2.1 ≠ 1 := by
    intro h
    exact hz.2 ⟨0, (mergedDomain_output d e a hc q.1 hr _).trans h.symm⟩
  have hsrc : ContMDiff IN 𝓘(ℝ, ℝ × ℂ) ∞ src :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hTgt : ContMDiff IN I ∞ tgt := contMDiff_snd.comp contMDiff_snd
  have hRoot : ContMDiffAt IN 𝓘(ℝ, ℂ) ∞ root q :=
    (marginRootInverse_contDiffAt d q.1 q.2.1).contMDiffAt.comp q hsrc.contMDiffAt
  have hChild : ContMDiffAt IN 𝓘(ℝ, ℂ) ∞ child q :=
    (marginChildInverse_contDiffAt d e a hc hr hz.1 hq₁).contMDiffAt.comp q hsrc.contMDiffAt
  have hrS : root q ∈ d.surface := mergedDomain_inv_mapsTo_root d e a hc q.1 hr hr' hz
  have hcS : child q ∈ e.surface := by
    change marginChildInverse d e a hc (q.1, q.2.1) ∈ e.surface
    rw [marginChildInverse_eq d e a hc q.1 hr hr' hz]
    exact mergedDomain_inv_mapsTo_child d e a hc q.1 hr hr' hz
  apply ContMDiffAt.contMDiffWithinAt
  unfold marginSewnPairStructure AffineEndRadii.blendWithOutput
  refine compatibleStructureBlend_contMDiffAt h₀ J
    (fun i y ↦ AffineEndRadii.pathsWithOutput_compatible e hc Q _ (R.preparedStructure_compatible P h₀ _) _ i)
    (fun i y ↦ C.structureWeight i (child y))
    (fun i y ↦ C.structureWeight_nonneg i (child y)) (fun y ↦ C.structureWeight_sum (child y))
    hTgt.contMDiffAt (fun i ↦ ?_) (fun i ↦ ?_)
  · exact (C.structureWeight_contDiffAt i hcS).contMDiffAt.comp q hChild
  · cases i using Fin.cases with
    | zero =>
      simpa only [J, AffineEndRadii.pathsWithOutput, Fin.cases_zero, Function.comp_def] using
        (R.preparedStructure_contMDiffAt P h₀ (p := (root q, tgt q)) hrS).comp q
          (hRoot.prodMk hTgt.contMDiffAt)
    | succ i =>
      have ht : ContMDiffAt IN 𝓘(ℝ) ∞ (fun y ↦ affineNeckTime e i (child y)) q :=
        (unaryTime_contDiffAt _ (surface_subset_affineNeck e i hcS)).contMDiffAt.comp q hChild
      simpa only [J, AffineEndRadii.pathsWithOutput, Fin.cases_succ, AffineEndRadii.pairAt,
        AffineEndRadii.endReference, id_eq, tgt, freezeSmooth_endomorphism, Function.comp_def] using
        ((Q i.succ).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp q (ht.prodMk hTgt.contMDiffAt))

/-- The sewn structure on a punctured boundary point is the common pair endpoint structure. -/
theorem marginSewnPairStructure_boundary (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    (hP₀ : ∀ i x, (P i).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hP₁ : ∀ i x, (P i).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    (hQ₀ : ∀ i x, (Q i).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hQ₁ : ∀ i x, (Q i).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    {z : ℂ} (hz : z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface) (hb : z ∈ discBoundary) :
    marginSewnPairStructure d e a hc R C P Q h₀ r z = J₀ := by
  let u := marginRootInverse d (r,z)
  let w := marginChildInverse d e a hc (r,z)
  let F := childGauge d e a hc r hr
  have hu : u ∈ d.surface := mergedDomain_inv_mapsTo_root d e a hc r hr hr' hz
  have hub : u ∈ discBoundary := (outputFrame d).symm.boundary hb
  have hwF : w = F.invFun z := marginChildInverse_eq d e a hc r hr hr' hz
  have hw : w ∈ e.surface := hwF.symm ▸ mergedDomain_inv_mapsTo_child d e a hc r hr hr' hz
  have hwb : w ∈ discBoundary := hwF.symm ▸ F.symm.boundary hb
  have hrJ := R.preparedStructure_boundary P h₀ hP₀ hP₁ hu hub
  ext x v
  change ((marginSewnPairStructure d e a hc R C P Q h₀ r z).toEndomorphism x) v = J₀.toEndomorphism x v
  congr 1
  unfold marginSewnPairStructure AffineEndRadii.blendWithOutput
  apply compatibleStructureBlend_endomorphism_eq_ref
  intro i _
  cases i using Fin.cases with
  | zero =>
    rw [AffineEndRadii.pathsWithOutput, Fin.cases_zero]
    exact congrArg (fun K : SmoothAlmostComplexStructure I M ↦ K.toEndomorphism x) hrJ
  | succ i =>
    change ((Q i.succ).complexStructure.freezeSmooth (affineNeckTime e i w)).toEndomorphism x = _
    rw [freezeSmooth_endomorphism, affineNeckTime]
    rcases unaryTime_boundary _ (surface_subset_affineNeck e i hw) hwb with h | h
    · rw [h, hQ₀]
    · rw [h, hQ₁]

end JainFirst.NativeInterface.V2.MarkedAffineSplice

