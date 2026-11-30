module

public import JainFirst.Floer.AffinePositiveHamiltonianSmooth
public import JainFirst.NativeInterface.V2.AffineRawMarginPositive
import all JainFirst.Floer.AffinePositiveHamiltonianSmooth
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.Coherence
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Joint smoothness of exact Hamiltonian gluing on the repaired affine cut cover. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

private def marginSourceCut (v : Fin (T.edges + 1)) : Set (SewingParameters T.edges b × ℂ) :=
  {q | ∃ hp : SewingPositive q.1, q.2 ∈ (T.affineMarginCutFamily hT q.1 (fun e ↦ (hp e).le)).region v}

private def marginImageCut (v : Fin (T.edges + 1)) : Set (SewingParameters T.edges b × ℂ) :=
  {q | q ∈ T.affinePositiveSurface hT b ∧ (q.1,T.affinePathInverse hT v q) ∈ T.marginSourceCut hT v}

private theorem marginImageCut_cover : (⋃ v, T.marginImageCut hT (b := b) v) = T.affinePositiveSurface hT b := by
  have hsub (v : Fin (T.edges + 1)) : T.marginImageCut hT (b := b) v ⊆ T.affinePositiveSurface hT b :=
    fun _ hq ↦ hq.1
  apply subset_antisymm (iUnion_subset hsub)
  rintro ⟨p,y⟩ ⟨hp,hy⟩
  let C := T.affineMarginCutFamily hT p (fun e ↦ (hp e).le)
  have hY := hy
  rw [affineParentDomain_surface T hT p hp] at hY
  obtain ⟨v,_,z,hz,he⟩ := C.covers 0 y hY
  refine mem_iUnion.mpr ⟨v,⟨⟨hp,hy⟩,hp,?_⟩⟩
  let g := (T.affineContract hT p (fun e ↦ (hp e).le)).gauge v
  change T.affinePathInverse hT v (p,y) ∈ C.region v
  rw [T.affinePathInverse_eq_actual hT p hp v hy, ← he]
  rw [g.inverse.1 (C.region_subset_surface v hz).1]
  exact hz

private theorem marginImageCut_open (v : Fin (T.edges + 1)) :
    IsOpen {q : T.affinePositiveSurface hT b | q.val ∈ T.marginImageCut hT v} := by
  let P := SewingParameters T.edges b
  let S := T.affinePositiveSurface hT b
  let U := {q : P × ℂ | q.2 ∈ (T.domain v).surface}
  let F (q : P × ℂ) := (q.1,T.affinePathInverse hT v q)
  have hF : ContinuousOn F S := by
    apply continuousOn_fst.prodMk
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    exact (T.affinePathInverse_contDiffAt hT p hp v hz).continuousAt.continuousWithinAt
  have hfClosed {q : P × ℂ} (hq : q ∈ S) : (F q).2 ∈ closedDisc := by
    obtain ⟨hp,hz⟩ := hq
    change T.affinePathInverse hT v q ∈ closedDisc
    rw [T.affinePathInverse_eq_actual hT q.1 hp v hz]
    exact ((T.affineContract hT q.1 (fun e ↦ (hp e).le)).gauge v).mapsTo_closed_inv hz.1
  have hopen : IsOpen {q : U | q.val ∈ T.marginSourceCut hT v} :=
    T.isOpen_affineMarginCutFamily_positiveRegion hT v
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hopen
  let H (q : S) : P × ℂ := F q.val
  have hH : Continuous H := continuousOn_iff_continuous_domRestrict.mp hF
  have hEq : {q : S | q.val ∈ T.marginImageCut hT v} =
      H ⁻¹' ((Prod.snd ⁻¹' (range (T.domain v).puncture)ᶜ) ∩ W) := by
    ext q
    change (q.val ∈ S ∧ F q.val ∈ T.marginSourceCut hT v) ↔
      (F q.val).2 ∈ (range (T.domain v).puncture)ᶜ ∧ F q.val ∈ W
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨hp,hpZ⟩ := h
      have hD : F q.val ∈ U := (T.affineMarginCutFamily hT q.val.1 (fun e ↦ (hp e).le)).region_subset_surface v hpZ
      exact ⟨hD.2, (Set.ext_iff.mp he ⟨F q.val,hD⟩).mpr ⟨hp,hpZ⟩⟩
    · rintro ⟨hP,hW⟩
      have hD : F q.val ∈ U := ⟨hfClosed q.property,hP⟩
      exact ⟨q.property, (Set.ext_iff.mp he ⟨F q.val,hD⟩).mp hW⟩
  rw [hEq]
  exact (((T.domain v).isOpen_compl_punctures.preimage continuous_snd).inter hW).preimage hH

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem marginLocalHamiltonian_smooth (v : Fin (T.edges + 1))
    (D : PolygonData (T.domain v) form) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ, SewingParameters T.edges b × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (SewingParameters T.edges b × ℂ) × M ↦ D.hamiltonianForm (T.affinePathInverse hT v q.1) q.2
        (fderiv ℝ (fun z ↦ T.affinePathInverse hT v (q.1.1,z)) q.1.2 w))
      (T.marginImageCut hT v ×ˢ univ) := by
  let P := SewingParameters T.edges b
  let F (q : (P × ℂ) × M) : P × ℂ × M := (q.1.1,q.1.2,q.2)
  have hp : ContMDiff (𝓘(ℝ, P × ℂ).prod I) 𝓘(ℝ,P) ∞ (fun q : (P × ℂ) × M ↦ q.1.1) :=
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : P × ℂ → P)).contMDiff.comp contMDiff_fst
  have hz : ContMDiff (𝓘(ℝ, P × ℂ).prod I) 𝓘(ℝ,ℂ) ∞ (fun q : (P × ℂ) × M ↦ q.1.2) :=
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : P × ℂ → ℂ)).contMDiff.comp contMDiff_fst
  have hF : ContMDiff (𝓘(ℝ, P × ℂ).prod I) (𝓘(ℝ,P).prod (𝓘(ℝ,ℂ).prod I)) ∞ F :=
    hp.prodMk (hz.prodMk contMDiff_snd)
  have hInv (q : P × ℂ) (hq : q ∈ T.marginImageCut hT v) : ContDiffAt ℝ ∞ (T.affinePathInverse hT v) q := by
    obtain ⟨hp,hS⟩ := hq.1
    exact T.affinePathInverse_contDiffAt hT q.1 hp v hS
  have hMap : MapsTo (T.affinePathInverse hT (b := b) v) (T.marginImageCut hT v) (T.domain v).surface := by
    intro q hq
    obtain ⟨hp,hz⟩ := hq.2
    exact (T.affineMarginCutFamily hT q.1 (fun e ↦ (hp e).le)).region_subset_surface v hz
  exact (polygonHamiltonian_pullbackFamily_smooth D hInv hMap w).comp hF.contMDiffOn (fun _ hq ↦ hq.1)

/-- Literal agreement on the repaired affine cut cover gives joint smoothness
of the same Hamiltonian coefficients throughout the positive parent family. -/
theorem affineMarginHamiltonianForm_family_smooth
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
    (K : SewingParameters T.edges b → ℂ → M → ℂ →L[ℝ] ℝ)
    (hK : ∀ (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (z : ℂ),
      let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
      let g := (T.affineContract hT p hnn).gauge v
      z ∈ (T.affineMarginCutFamily hT p hnn).region v → ∀ x w,
        K p (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z w) = (D v).hamiltonianForm z x w) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ, SewingParameters T.edges b × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (SewingParameters T.edges b × ℂ) × M ↦ K q.1.1 q.1.2 q.2 w)
      (T.affinePositiveSurface hT b ×ˢ univ) := by
  apply source_contMDiffOn_of_open_cover (fun v _ hq ↦ (hq : _ ∈ T.marginImageCut hT v).1)
    (T.marginImageCut_open hT) (T.marginImageCut_cover hT).ge
  intro v
  apply (T.marginLocalHamiltonian_smooth hT v (D v) w).congr
  rintro ⟨⟨p,y⟩,x⟩ ⟨⟨⟨hp,hy⟩,⟨_,hz⟩⟩,_⟩
  change SewingPositive p at hp
  change y ∈ (T.affineParentDomain hT p hp).surface at hy
  let g := (T.affineContract hT p (fun e ↦ (hp e).le)).gauge v
  rw [T.affinePathInverse_eq_actual hT p hp v hy] at hz ⊢
  rw [← T.affinePathInverse_fderivWithin_actual hT p hp v hy]
  have hInv : fderivWithin ℝ g.toFun closedDisc (g.invFun y) (fderivWithin ℝ g.invFun closedDisc y w) = w :=
    inverse_differential g.symm hy.1 w
  have h := hK p hp v (g.invFun y) hz x (fderivWithin ℝ g.invFun closedDisc y w)
  change K p (g.toFun (g.invFun y)) x
      (fderivWithin ℝ g.toFun closedDisc (g.invFun y) (fderivWithin ℝ g.invFun closedDisc y w)) = _ at h
  rw [g.inverse.2 hy.1, hInv] at h
  exact h

end JainFirst.NativeInterface.V2.DomainTree
