module

public import JainFirst.Floer.CalibratedBlockStructures
public import JainFirst.Floer.StructureChartReadback
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import all JainFirst.Floer.CalibratedBlockStructures
import all JainFirst.Floer.V4.Coherence
import Mathlib.Order.Filter.Finite

/-! The actual signed component model is smooth on a parameter neighborhood of every compact body. -/

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice ProjectiveBlock

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n m : ℕ} {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
  {ds : ℕ → PolygonDomain (n + 1)} {d : PolygonDomain (m + 1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "A" => (Fin (n + 1) → ℂ) × (ConsecutiveMarkBlock (m + 1) → ℝ)
local notation "Q" => ProjectiveBlockStructureSource (n + 1) (m + 1)
local notation "expand" => ComponentBlockLayout.expandBlock (componentLimit_blockLayout hm hφ)
local notation "α₀" => limitBlockStructureParameters d π

private def modelGuards (q : Q) : Prop :=
  (∀ B : ConsecutiveMarkBlock (m + 1),
    radialDiff (outputHalfPlaneCoordinate d q.2) (q.1.1 (expand B).first) ≠ 0 ∧
    q.1.1 (expand B).last ≠ 1 ∧
    ∀ j, (expand B).IsNeighbor j → q.1.1 (expand B).first ≠ q.1.1 j) ∧
  ∀ B : ConsecutiveMarkBlock (m + 1), outputHalfPlaneCoordinate d q.2 ≠ (q.1.2 B : ℂ)

private theorem modelGuards_eventually {z : ℂ} (hz : z ∈ d.surface) :
    ∀ᶠ q in 𝓝 (α₀,z), modelGuards hm hφ q := by
  classical
  let a : Q := (α₀,z)
  have hW : ContinuousAt (fun q : Q ↦ outputHalfPlaneCoordinate d q.2) a :=
    (contDiffAt_outputHalfPlaneCoordinate (d := fun _ : Q ↦ d) contDiffAt_const contDiffAt_snd hz).continuousAt
  have hMark (j : Fin (n + 1)) : ContinuousAt (fun q : Q ↦ q.1.1 j) a :=
    ((continuous_apply j).comp (continuous_fst.comp continuous_fst)).continuousAt
  have hCenter (B : ConsecutiveMarkBlock (m + 1)) : ContinuousAt (fun q : Q ↦ (q.1.2 B : ℂ)) a :=
    (Complex.continuous_ofReal.comp ((continuous_apply B).comp (continuous_snd.comp continuous_fst))).continuousAt
  have hAll : ∀ᶠ q : Q in 𝓝 a, ∀ B : ConsecutiveMarkBlock (m + 1),
      radialDiff (outputHalfPlaneCoordinate d q.2) (q.1.1 (expand B).first) ≠ 0 ∧
      q.1.1 (expand B).last ≠ 1 ∧
      ∀ j, (expand B).IsNeighbor j → q.1.1 (expand B).first ≠ q.1.1 j := by
    apply Filter.eventually_all.2
    intro B
    obtain ⟨hr,hl,hn⟩ := componentLimit_projectiveBlockMask_guards hm hφ B _
      (outputHalfPlaneCoordinate_ne_mark d hz B.first)
    have hR : ContinuousAt (fun q : Q ↦ radialDiff (outputHalfPlaneCoordinate d q.2) (q.1.1 (expand B).first)) a :=
      contDiff_radialDiff.continuous.continuousAt.comp (hW.prodMk (hMark (expand B).first))
    have hL := (hMark (expand B).last).eventually_ne hl
    have hN : ∀ᶠ q : Q in 𝓝 a, ∀ j, (expand B).IsNeighbor j → q.1.1 (expand B).first ≠ q.1.1 j := by
      apply Filter.eventually_all.2
      intro j
      by_cases hj : (expand B).IsNeighbor j
      · exact ((hMark (expand B).first).sub (hMark j)).eventually_ne (sub_ne_zero.mpr (hn j hj)) |>.mono
          (fun _ h _ ↦ sub_ne_zero.mp h)
      · exact .of_forall fun _ h ↦ (hj h).elim
    exact (hR.eventually_ne hr).and (hL.and hN)
  have hC : ∀ᶠ q : Q in 𝓝 a, ∀ B : ConsecutiveMarkBlock (m + 1),
      outputHalfPlaneCoordinate d q.2 ≠ (q.1.2 B : ℂ) := by
    apply Filter.eventually_all.2
    intro B
    exact (hW.sub (hCenter B)).eventually_ne (sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark d hz B.first)) |>.mono
      (fun _ h ↦ sub_ne_zero.mp h)
  exact hAll.and hC

/-- For any compact component subset, the actual compatible model has a jointly smooth signed
neighborhood in the calibrated parameters and is smooth within the original source up to its sides. -/
theorem exists_projectiveBlockStructure_smoothNearCompact
    (P : O → O → StripData form) (h₀ : form.Compatible J₀) (F : Set ℂ) (hF : IsCompact F)
    (hFS : F ⊆ d.surface) (x₀ : M) :
    ∃ (U : Set A) (V : Set ℂ), IsOpen U ∧ IsOpen V ∧ α₀ ∈ U ∧ F ⊆ V ∧
      ContDiffOn ℝ ∞ (fun p : A × (ℂ × E) ↦ inTangentCoordinates I I id id
        ((projectiveBlockStructure P Y h₀ d expand (p.1,p.2.1)).toEndomorphism)
          x₀ ((extChartAt I x₀).symm p.2.2))
        (U ×ˢ ((d.surface ∩ V) ×ˢ (extChartAt I x₀).target)) := by
  let G : Set Q := {q | modelGuards hm hφ q}
  have hI : ({α₀} : Set A) ×ˢ F ⊆ interior G := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    change a = α₀ at ha
    subst a
    exact mem_interior_iff_mem_nhds.2 (modelGuards_eventually hm hφ (hFS hz))
  obtain ⟨U,V,hU,hV,h₀U,hFV,hUV⟩ := generalized_tube_lemma isCompact_singleton hF isOpen_interior hI
  refine ⟨U,V,hU,hV,h₀U (mem_singleton _),hFV,?_⟩
  let S : Set Q := U ×ˢ (d.surface ∩ V)
  have hSmooth : ContMDiffOn (𝓘(ℝ,Q).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : Q × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((projectiveBlockStructure P Y h₀ d expand p.1).toEndomorphism p.2)) (S ×ˢ univ) := by
    intro p hp
    have hg : modelGuards hm hφ p.1 := interior_subset (hUV ⟨hp.1.1,hp.1.2.2⟩)
    exact (projectiveBlockStructure_contMDiffAt P Y h₀ d expand hp.1.2.1 hg.1 hg.2).contMDiffWithinAt
  have hRead := structureFamily_contDiffOn_inTangentCoordinates
    (projectiveBlockStructure P Y h₀ d expand) S hSmooth x₀
  let R (p : A × (ℂ × E)) : Q × E := ((p.1,p.2.1),p.2.2)
  have hR : ContDiff ℝ ∞ R :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have hMap : MapsTo R (U ×ˢ ((d.surface ∩ V) ×ˢ (extChartAt I x₀).target))
      (S ×ˢ (extChartAt I x₀).target) := fun _ hp ↦ ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
  exact hRead.comp hR.contDiffOn hMap

end JainFirst.NativeInterface.V2

