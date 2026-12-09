module

public import JainFirst.Floer.AffineCenteredAdditiveFamily
public import JainFirst.Floer.AffineCenteredExclusiveGerms
public import JainFirst.Floer.AffineCenteredStructureFamily
public import JainFirst.Floer.AffineFibrePairData
import all JainFirst.Floer.AffineCenteredJointTopology
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.EdgeContraction

/-! Actual polygon perturbations on every compressed positive centered affine fibre. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (P : O × O → StripData form) (h₀ : form.Compatible J₀)

local notation "B" => SewingParameters T.edges b
local notation "S" => T.compressedAffinePositiveSurface hT R b
local notation "Q" => (fun v ↦ P ∘ T.punctureLabels v)
local notation "K" => T.compressedCenteredAdditiveForm hT R Q J₀ h₀

/-- The actual explicit additive Hamiltonian and the one jointly smooth compatible family
give polygon data on every positive fibre with both literal profiles on common inherited collars. -/
theorem exists_compressedCenteredPairData
    (hP₀ : ∀ l x, (P l).complexStructure.tangentEndomorphism (0,x) = J₀.toEndomorphism x)
    (hP₁ : ∀ l x, (P l).complexStructure.tangentEndomorphism (1,x) = J₀.toEndomorphism x) :
    ∃ J : (B × ℂ) → SmoothAlmostComplexStructure I M,
      ContMDiffOn (𝓘(ℝ, B × ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : (B × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          q.2 ((J q.1).toEndomorphism q.2)) (S ×ˢ univ) ∧
      ∀ (p : B) (hp : SewingPositive p),
        let q := T.affineMarginSewingParameters hT R p
        let hq := T.affineMarginSewingParameters_positive hT R p hp
        let A := T.affineContract hT q (fun e ↦ (hq e).le)
        let C := T.affineCenteredCutFamily hT R q hq (T.affineMarginSewingParameters_inner_lt_outer hT R p hp)
        let d := A.contraction.tree.domain 0
        ∃ (D : PolygonData d form) (G : ∀ i, AffineFibreEnd C 0 i),
          (∀ z x, D.hamiltonianForm z x = K p z x) ∧ D.complexStructure = (fun z ↦ J (p,z)) ∧
          (∀ i, let U := endHalfStrip (decide (i = 0))
            let e := D.endChart i
            let pair := P (A.contraction.tree.punctureLabels 0 i)
            e = (G i).chart ∧ e.toFun '' U ⊆ C.exclusiveImage (G i).vertex ∧
            (∀ u ∈ U, ∀ x,
              (∀ τ, D.hamiltonianForm (e.toFun u) x (fderivWithin ℝ e.toFun U u τ) = τ.2 * pair.hamiltonian (u.2,x)) ∧
              (D.complexStructure (e.toFun u)).toEndomorphism x = pair.complexStructure.tangentEndomorphism (u.2,x))) ∧
          ∀ z ∈ d.surface, z ∈ discBoundary → D.complexStructure z = J₀ ∧
            ∀ x, D.hamiltonianForm z x (Complex.I * z) = 0 := by
  obtain ⟨J,hC,hJs,hJ⟩ := T.exists_compressedCenteredStructure hT (b := b) R P h₀
  refine ⟨J,hJs,?_⟩
  intro p hp q hq A C d
  let D (v : Fin (T.edges + 1)) := (R v).polygonDataWithPairStructures (Q v) h₀
  have hB := T.affineMarginSewingParameters_inner_lt_outer hT R p hp
  have hI := T.affineCenteredCutFamily_exclusiveInputGerms hT R q hq hB
  have hO := T.affineCenteredCutFamily_exclusiveOutputGerms hT R q hq hB
  have hPair (e : Fin T.edges) : (Q (T.parent e)) (T.slot e).succ = (Q e.succ) 0 := congrArg P (nodalInput_labels hT e)
  have hSrc : d.surface = (T.affineParentDomain hT q hq).surface := (affineParentDomain_surface T hT q hq).symm
  have hPull (v : {v // A.contraction.vertex v = 0}) (z : ℂ) (hz : z ∈ C.region v.val) (x : M) (τ : ℂ) :
      K p ((A.gauge v.val).toFun z) x (fderivWithin ℝ (A.gauge v.val).toFun closedDisc z τ) =
        (D v.val).hamiltonianForm z x τ := by
    have h := T.compressedCenteredAdditiveForm_pullback hT R Q J₀ h₀ hPair p hp v.val z hz x τ
    rw [AffineEndRadii.polygonData_form] at h
    simpa only [D, AffineEndRadii.polygonDataWithPairStructures_form, AffineEndRadii.polygonData_form] using h
  have hSide (v : Fin (T.edges + 1)) (z : ℂ) (hz : z ∈ (T.domain v).surface) (hb : z ∈ discBoundary) :
      (D v).complexStructure z = J₀ ∧ ∀ x, (D v).hamiltonianForm z x (Complex.I * z) = 0 := by
    refine ⟨(R v).preparedStructure_boundary (Q v) h₀ (fun i ↦ hP₀ _) (fun i ↦ hP₁ _) hz hb,fun x ↦ ?_⟩
    simpa only [D, AffineEndRadii.polygonDataWithPairStructures_form, AffineEndRadii.polygonData_form] using
      (R v).polygonData_zeroBoundary (Q v) J₀ h₀ hz hb x
  apply C.exists_polygonData_of_pairPullbacks hI hO 0 D P (K p) (fun z ↦ J (p,z))
    (fun v z hz ↦ hPull v z hz) (fun v z hz ↦ hJ p hp v.val z hz)
    (fun v i _ hu x ↦ (R v).polygonDataWithPairStructures_matchesEnds (Q v) h₀ i hu x) hSide
  · intro τ
    let ψ (w : ℂ × M) : B × ℂ × M := (p,w)
    have hψ : ContMDiff (𝓘(ℝ,ℂ).prod I) (𝓘(ℝ,B).prod (𝓘(ℝ,ℂ).prod I)) ∞ ψ :=
      (contMDiff_const (c := p)).prodMk contMDiff_id
    exact (T.compressedCenteredAdditiveForm_smooth hT R Q J₀ h₀ τ).comp hψ.contMDiffOn
      (fun _ hw ↦ ⟨hp,hSrc ▸ hw.1⟩)
  · let ψ (w : ℂ × M) : (B × ℂ) × M := ((p,w.1),w.2)
    have ρ : ContDiff ℝ ∞ (fun z : ℂ ↦ (p,z)) := (contDiff_const (c := p)).prodMk contDiff_id
    have hψ : ContMDiff (𝓘(ℝ,ℂ).prod I) (𝓘(ℝ,B × ℂ).prod I) ∞ ψ :=
      (ρ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hJs.comp hψ.contMDiffOn (fun _ hw ↦ ⟨⟨hp,hSrc ▸ hw.1⟩,hw.2⟩)
  · exact fun z _ ↦ hC (p,z)

end JainFirst.NativeInterface.V2.DomainTree

