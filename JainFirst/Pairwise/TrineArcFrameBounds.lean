module

public import JainFirst.Pairwise.TrineGlobalTransport
import JainFirst.Pairwise.TrineGlobalAntipodal
import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-! Uniform bounds for the native derivatives of the two trine circle maps. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "A" => Vec3 × (Vec3 × Vec3)
local notation "IA" => 𝓘(ℝ, A)
local notation "IV" => 𝓘(ℝ, Vec3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

private def trineInclusion : TrineProduct → A :=
  Prod.map (↑) (Prod.map (↑) (↑))

private theorem trineInclusion_contMDiff : ContMDiff I₃ IA ∞ trineInclusion := by
  have h : ContMDiff (𝓡 2) IV ∞ ((↑) : UnitSphere → Vec3) := contMDiff_coe_sphere
  simpa +instances only [trineInclusion, ModelProd, ← modelWithCornersSelf_prod,
    chartedSpaceSelf_prod] using h.prodMap (h.prodMap h)

/-- The ambient inclusion reads the native product model norm pointwise. -/
private theorem norm_mvfderiv_trineInclusion (p : TrineProduct) (v : TangentSpace I₃ p) :
    ‖mvfderiv I₃ trineInclusion p v‖ = ‖tangentSpaceCastModel I₃ p v‖ := by
  let c : UnitSphere → Vec3 := (↑)
  have hc : ContMDiff (𝓡 2) IV ∞ c := contMDiff_coe_sphere
  have hproj (l : A →L[ℝ] Vec3) (q : TrineProduct → UnitSphere)
      (hl : (l : A → Vec3) ∘ trineInclusion = c ∘ q)
      (hq : MDifferentiableAt I₃ (𝓡 2) q p) :
      l (mvfderiv I₃ trineInclusion p v) =
        mvfderiv (𝓡 2) c (q p) (mfderiv I₃ (𝓡 2) q p v) := by
    have h := mfderiv_comp_apply p l.differentiableAt.mdifferentiableAt
      ((trineInclusion_contMDiff p).mdifferentiableAt (by simp)) v
    rw [hl, ContinuousLinearMap.mfderiv_eq] at h
    exact h.symm.trans (mfderiv_comp_apply p ((hc (q p)).mdifferentiableAt (by simp)) hq v)
  let l := ContinuousLinearMap.snd ℝ Vec3 (Vec3 × Vec3)
  have h₁ := hproj (ContinuousLinearMap.fst ℝ Vec3 (Vec3 × Vec3)) Prod.fst rfl
    mdifferentiableAt_fst
  have h₂ := hproj ((ContinuousLinearMap.fst ℝ Vec3 Vec3).comp l) (Prod.fst ∘ Prod.snd) rfl
    (mdifferentiableAt_fst.comp p mdifferentiableAt_snd)
  have h₃ := hproj ((ContinuousLinearMap.snd ℝ Vec3 Vec3).comp l) (Prod.snd ∘ Prod.snd) rfl
    (mdifferentiableAt_snd.comp p mdifferentiableAt_snd)
  rw [mfderiv_fst] at h₁
  rw [mfderiv_comp_apply p mdifferentiableAt_fst mdifferentiableAt_snd,
    mfderiv_fst, mfderiv_snd] at h₂
  rw [mfderiv_comp_apply p mdifferentiableAt_snd mdifferentiableAt_snd,
    mfderiv_snd, mfderiv_snd] at h₃
  have hd : mvfderiv I₃ trineInclusion p v = (mvfderiv (𝓡 2) c p.1 v.1,
      (mvfderiv (𝓡 2) c p.2.1 v.2.1, mvfderiv (𝓡 2) c p.2.2 v.2.2)) :=
    Prod.ext h₁ (Prod.ext h₂ h₃)
  rw [hd]
  change _ = ‖(show E₂ × (E₂ × E₂) from v)‖
  simp only [Prod.norm_def, c, Floer.V4.norm_mvfderiv_unitSphere_coe]
  rfl

/-- On every compact subset of the native circle domain, one positive constant controls both
the differential and its inverse in the native model norms. -/
theorem exists_circleMap_frameNormBounds (other : Bool) {K : Set ambientDomain}
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ v : Space,
      ‖tangentSpaceCastModel I₃ (circleMap other z) (mfderiv IS I₃ (circleMap other) z v)‖ ≤
        C * ‖v‖ ∧
      ‖v‖ ≤ C *
        ‖tangentSpaceCastModel I₃ (circleMap other z) (mfderiv IS I₃ (circleMap other) z v)‖ := by
  let f : ambientDomain → A := trineInclusion ∘ circleMap other
  let g : Space → A := Function.extend (Subtype.val : ambientDomain → Space) f 0
  have hf : ContMDiff IS IA ∞ f := trineInclusion_contMDiff.comp (contMDiff_circleMap other)
  have hg : ContDiffOn ℝ ∞ g (ambientDomain : Set Space) := by
    intro x hx
    exact ((hf ⟨x, hx⟩).extend_subtypeVal 0).contDiffAt.contDiffWithinAt
  let D (z : ambientDomain) : Space →L[ℝ] A := fderiv ℝ g (z : Space)
  have hD : Continuous D :=
    (hg.continuousOn_fderiv_of_isOpen ambientDomain.isOpen (by simp)).domRestrict
  have hgcomp : g ∘ (Subtype.val : ambientDomain → Space) = f :=
    Function.extend_comp Subtype.val_injective f 0
  have hnorm (z : ambientDomain) (v : Space) : ‖D z v‖ =
      ‖tangentSpaceCastModel I₃ (circleMap other z)
        (mfderiv IS I₃ (circleMap other) z v)‖ := by
    have h₁ := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (J := IS) (I := IA) (f := g) (x := z) v
    rw [hgcomp, mfderiv_eq_fderiv] at h₁
    have h₂ := mfderiv_comp_apply z
      ((trineInclusion_contMDiff (circleMap other z)).mdifferentiableAt (by simp))
      (((contMDiff_circleMap other) z).mdifferentiableAt (by simp)) v
    have hgDeriv : (show A from mfderiv IS IA f z v) = D z v := h₁
    have hcDeriv : (show A from mfderiv IS IA f z v) = mvfderiv I₃ trineInclusion
        (circleMap other z) (mfderiv IS I₃ (circleMap other) z v) := h₂
    exact (congrArg norm (hgDeriv.symm.trans hcDeriv)).trans (norm_mvfderiv_trineInclusion _ _)
  have hinj (z : ambientDomain) : Injective (D z) := by
    apply (D z).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change D z v = 0 at hv
    have hv' := hnorm z v
    rw [hv, norm_zero, eq_comm, norm_eq_zero] at hv'
    apply ((circleMap_localDiffeomorph other z).isInvertible_mfderiv (by simp)).injective
    apply (tangentSpaceCastModel I₃ (circleMap other z)).injective
    simpa only [map_zero] using hv'
  obtain ⟨C, hC, h⟩ := Floer.V4.exists_norm_bounds_of_compact_injective_family
    hK D hD.continuousOn (fun z _ ↦ hinj z)
  exact ⟨C, hC, fun z hz v ↦ hnorm z v ▸ h z hz v⟩

end JainFirst.Pairwise.TrineAmbient
