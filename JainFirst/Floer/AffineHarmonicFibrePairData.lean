module

public import JainFirst.Floer.AffineSelectedEndData
public import JainFirst.Floer.AffineHarmonicStructurePreservation
public import JainFirst.Floer.AffineHarmonicHamiltonianPreservation
public import JainFirst.Floer.AffineFibrePairData
public import JainFirst.Floer.AffineCenteredExclusiveGerms
import all JainFirst.NativeInterface.V2.AffineTreeCuts

/-! Actual fibre data with the common harmonic charts and literal full pair profiles. -/

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (T : DomainTree O) (hT : T.Valid) {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "Fibre" => EdgeSetContraction.tree (AffineContraction.contraction (A))
local notation "DP" => DomainTree.domain (Fibre) 0
local notation "R" => (fun v ↦ harmonicAffineEndRadii (T.domain v) (And.left hT v))
local notation "RP" => harmonicAffineEndRadii DP (And.left (EdgeSetContraction.valid (AffineContraction.contraction (A))) 0)

variable (hB : ∀ e, T.edgeDilation hT p.1 e * (harmonicAffineEndRadii (T.domain e.succ) (hT.1 e.succ)).output <
  T.affineEdgeOuterRadius hT (fun v ↦ harmonicAffineEndRadii (T.domain v) (hT.1 v)) e)

local notation "C" => T.affineCenteredCutFamily hT R p hp hB

set_option maxHeartbeats 1800000 in
/-- Exact pullbacks of the already selected fields on the actual harmonic cuts
produce a single polygon carrying those fields, literal boundary restrictions,
and the common full half-strip choice. -/
theorem exists_affineCenteredHarmonicPolygonData
    (P : O × O → StripData form) (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
    (K : ℂ → M → ℂ →L[ℝ] ℝ) (J : ℂ → SmoothAlmostComplexStructure I M)
    (hH : ∀ v, ((R) v).HamiltonianPlateaus (D v) (P ∘ T.punctureLabels v))
    (hS : ∀ v, ((R) v).StructurePlateaus (D v) (P ∘ T.punctureLabels v))
    (hK : ∀ v z, z ∈ (C).region v → ∀ x τ,
      K (((A).gauge v).toFun z) x (fderivWithin ℝ ((A).gauge v).toFun closedDisc z τ) = (D v).hamiltonianForm z x τ)
    (hJ : ∀ v z, z ∈ (C).region v → J (((A).gauge v).toFun z) = (D v).complexStructure z)
    (hSide : ∀ v z, z ∈ (T.domain v).surface → z ∈ discBoundary →
      (D v).complexStructure z = J₀ ∧ ∀ x, (D v).hamiltonianForm z x (Complex.I * z) = 0)
    (hKs : ∀ τ, ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : ℂ × M ↦ K q.1 q.2 τ) ((DP).surface ×ˢ univ))
    (hJs : ContMDiffOn (𝓘(ℝ, ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
      ((DP).surface ×ˢ univ))
    (hC : ∀ z ∈ (DP).surface, form.Compatible (J z)) :
    ∃ F : PolygonData DP form,
      (∀ z x, F.hamiltonianForm z x = K z x) ∧ F.complexStructure = J ∧
      (∀ j, F.endChart j = (RP).chart j) ∧
      (RP).HamiltonianPlateaus F (P ∘ (Fibre).punctureLabels 0) ∧
      (RP).StructurePlateaus F (P ∘ (Fibre).punctureLabels 0) ∧
      ∀ z ∈ (DP).surface, z ∈ discBoundary → F.complexStructure z = J₀ ∧
        ∀ x, F.hamiltonianForm z x (Complex.I * z) = 0 := by
  let G (v : Fin (T.edges + 1)) := ((R) v).selectEndCharts (D v)
  obtain ⟨F,_,hForm,hStructure,_,hBdry⟩ := (C).exists_polygonData_of_pairPullbacks
    (T.affineCenteredCutFamily_exclusiveInputGerms hT R p hp hB)
    (T.affineCenteredCutFamily_exclusiveOutputGerms hT R p hp hB) 0 G P K J
    (fun v z hz x τ ↦ by simpa only [G,AffineEndRadii.selectEndCharts_form] using hK v.val z hz x τ)
    (fun v z hz ↦ by simpa only [G,AffineEndRadii.selectEndCharts_structure] using hJ v.val z hz)
    (fun v i _ hq x ↦ ((R) v).selectEndCharts_matchesEnds (D v) (P ∘ T.punctureLabels v) (hH v) (hS v) i hq x)
    (fun v z hz hb ↦ by
      simpa only [G,AffineEndRadii.selectEndCharts_form,AffineEndRadii.selectEndCharts_structure]
        using hSide v z hz hb) hKs hJs hC
  have hF (v : Fin (T.edges + 1)) (z : ℂ) (hz : z ∈ (C).region v) (x : M) :
      (F.hamiltonianForm (((A).gauge v).toFun z) x).comp (fderivWithin ℝ ((A).gauge v).toFun closedDisc z) =
        (D v).hamiltonianForm z x := by
    ext τ
    rw [ContinuousLinearMap.comp_apply,hForm]
    exact hK v z hz x τ
  have hP := T.affineCentered_preserves_hamiltonianPlateaus hT p hp hB P D F hH hF
  have hQ := T.affineCentered_preserves_structurePlateaus hT p hp hB P D F hS
    (fun v z hz ↦ by rw [hStructure]; exact hJ v z hz)
  let F' := (RP).selectEndCharts F
  have hnF (z : ℂ) (x : M) : F'.hamiltonianForm z x = F.hamiltonianForm z x := (RP).selectEndCharts_form F z x
  have hnJ : F'.complexStructure = F.complexStructure := funext ((RP).selectEndCharts_structure F)
  refine ⟨F',fun z x ↦ (hnF z x).trans (hForm z x),hnJ.trans hStructure,
    (RP).selectEndCharts_chart F,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i z hz hc x
    rw [hnF]
    exact hP.input i hz hc x
  · intro z hz hc x
    rw [hnF]
    exact hP.output hz hc x
  · intro i z hz hc
    rw [hnJ]
    exact hQ.input i hz hc
  · intro z hz hc
    rw [hnJ]
    exact hQ.output hz hc
  · intro z hz hb
    simpa only [hnF,hnJ] using hBdry z hz hb

end JainFirst.NativeInterface.V2.DomainTree

