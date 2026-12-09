module

public import JainFirst.PaperFaithful.Pearl2.TrineAxialAffineCoordinates
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstCount
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstCount
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
import all JainFirst.Floer.Disc
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-! Extend the literal moving stable-cell normal coordinate to the
affine ambient chart using a smooth retraction to the actual trine. -/

public noncomputable section

open Filter Function Manifold Metric Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

local notation "V" => TrineComplexCoordinates
local notation "Iₚ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The projective coordinate used by the moving physical input cell
has a smooth extension to a fixed affine target neighbourhood of the
entire axial boundary. It agrees with the physical coordinate on the trine. -/
theorem exists_extended_movedProjectiveEvaluation (i : Fin 3) (e : T × P → P)
    (he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ e) :
    ∃ U : Set V, IsOpen U ∧ (∀ w : Circle, triangleDiscCoordinates i w ∈ U) ∧
      ∃ E : T × V → P, ContMDiffOn 𝓘(ℝ, T × V) Iₚ ∞ E (univ ×ˢ U) ∧
        ∀ t (p : TrineLevel), p.val ∈ (axialAffineChart i).source →
          E (t, axialAffineChart i p.val) = e (t, projectiveTrineHomeomorph.symm p) := by
  let j : TrineLevel → TrineProduct := Subtype.val
  let j' := SmoothEmbedding.ofIsSmoothEmbedding j isLagrangianEmbedding_trineLevel.isSmoothEmbedding
  obtain ⟨W, hW, hJW, -, R, hR, hRJ⟩ := j'.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let ψ := axialAffineChart i
  let U := ψ.symm ⁻¹' W
  have hψs : ContMDiff 𝓘(ℝ, V) triangleModel ∞ ψ.symm := contMDiffOn_univ.1 (by
    simpa only [show ψ.symm.source = ψ.target from rfl, ψ, axialAffineChart_target] using ψ.symm.contMDiffOn)
  have hU : IsOpen U := hW.preimage hψs.continuous
  have hAx (w : Circle) : triangleDiscCoordinates i w ∈ U := by
    have h : (axialDisc i).map.val w ∈ W := by
      simpa only [j', SmoothEmbedding.ofIsSmoothEmbedding_apply, j, Disc.eval] using
        hJW (mem_range_self ((axialDisc i).map.val.eval
          ⟨w, mem_sphere_zero_iff_norm.2 w.norm_coe⟩))
    change ψ.symm (triangleDiscCoordinates i w) ∈ W
    rw [← axialAffineChart_axialDisc i w]
    exact (ψ.left_inv (axialDisc_mem_axialAffineChart i w)).symm ▸ h
  let R' : V → TrineLevel := R ∘ ψ.symm
  have hR' : ContMDiffOn 𝓘(ℝ, V) Iₚ ∞ R' U := hR.comp hψs.contMDiffOn (fun _ h ↦ h)
  let Q := projectiveTrineDiffeomorph.symm
  let E (v : T × V) := e (v.1, Q (R' v.2))
  have hE : ContMDiffOn 𝓘(ℝ, T × V) Iₚ ∞ E (univ ×ˢ U) := by
    have hs : ContMDiffOn 𝓘(ℝ, T × V) 𝓘(ℝ, V) ∞ (Prod.snd : T × V → V) (univ ×ˢ U) :=
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : T × V → V)).contMDiff.contMDiffOn
    have hf : ContMDiffOn 𝓘(ℝ, T × V) 𝓘(ℝ, T) ∞ (Prod.fst : T × V → T) (univ ×ˢ U) :=
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : T × V → T)).contMDiff.contMDiffOn
    exact he.comp_contMDiffOn (hf.prodMk (Q.contMDiff.comp_contMDiffOn (hR'.comp hs fun _ hz ↦ hz.2)))
  refine ⟨U, hU, hAx, E, hE, ?_⟩
  intro t p hp
  have hψ : ψ.symm.toPartialEquiv (ψ.toPartialEquiv p.val) = p.val := ψ.left_inv hp
  change e (t, Q (R (ψ.symm.toPartialEquiv (ψ.toPartialEquiv p.val)))) = _
  rw [hψ]
  have hRp : R p.val = p := by simpa only [j', SmoothEmbedding.ofIsSmoothEmbedding_apply, j] using hRJ p
  rw [hRp]
  rfl

/-- On the actual stable-cell normal neighbourhood the scalar
affine component of the extended projective evaluation is smooth. -/
theorem contDiffOn_extended_movedAffineNormal {U : Set V} (hU : IsOpen U)
    {E : T × V → P} (hE : ContMDiffOn 𝓘(ℝ, T × V) Iₚ ∞ E (univ ×ˢ U)) :
    IsOpen ((univ ×ˢ U) ∩ E ⁻¹' stableOneNormalNeighbourhood) ∧
      ContDiffOn ℝ ∞ (fun x : T × V ↦ affineChart (3 : Fin 4) (E x) (0 : Fin 3))
        ((univ ×ˢ U) ∩ E ⁻¹' stableOneNormalNeighbourhood) := by
  let W := (univ ×ˢ U) ∩ E ⁻¹' stableOneNormalNeighbourhood
  have hW : IsOpen W := hE.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod hU) isOpen_stableOneNormalNeighbourhood
  refine ⟨hW, fun x hx ↦ ?_⟩
  have hAt := hE.contMDiffAt ((isOpen_univ.prod hU).mem_nhds hx.1)
  exact (contMDiffAt_iff_contDiffAt.1 ((affineNormal_contMDiffAt (E x) hx.2.1).comp x hAt)).contDiffWithinAt

end JainFirst.PaperFaithful.Pearl2.Incidence
