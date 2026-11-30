module

public import JainFirst.NativeInterface.V2.SewingHamiltonianGluing
public import JainFirst.NativeInterface.V2.AffineTreeCutTopology
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.Coherence

/-!
Assemble the Hamiltonian one-form on each actual contracted affine fibre
using its verified cut cover and overlap inclusions. The hypotheses are
pointwise matching of the given covectors on the two actual thin regions.
-/

open Function Metric Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem sameGauge_fderivWithin (g : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) :
    fderivWithin ℝ (g.trans g.symm).toFun closedDisc z = ContinuousLinearMap.id ℝ ℂ := by
  have h : EqOn (g.trans g.symm).toFun id closedDisc := g.inverse.1
  rw [fderivWithin_congr' h hz]
  exact (hasFDerivWithinAt_id (𝕜 := ℝ) z closedDisc).fderivWithin (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)

/-- The verified affine cut patches glue the prescribed Hamiltonians on
every actual contracted fibre, with exact equality on each entire cut. -/
theorem affineFibreHamiltonianForm_exists (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (w : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (D : (v : Fin (T.edges + 1)) → PolygonData (T.domain v) form)
    (hmatch : let A := T.affineContract hT p hp
      ∀ (u v : {v // A.contraction.vertex v = w}), u.val ≠ v.val → ∀ z : ℂ,
        let f := (A.gauge u.val).trans (A.gauge v.val).symm
        (p, z) ∈ (T.affineSewingPatch hT b u.val).thin →
        (p, f.toFun z) ∈ (T.affineSewingPatch hT b v.val).thin → ∀ x v₀,
        (D v.val).hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v₀) =
          (D u.val).hamiltonianForm z x v₀) :
    let A := T.affineContract hT p hp
    let S := (A.contraction.tree.domain w).surface
    ∃ K : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v₀, ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun x : ℂ × M ↦ K x.1 x.2 v₀) (S ×ˢ univ)) ∧
      ∀ (v : {v // A.contraction.vertex v = w}) (z : ℂ),
        let C := T.affineSewingPatch hT b v.val
        (p, z) ∈ C.region → ∀ x v₀,
          K (C.embed p z) x (fderivWithin ℝ (C.embed p) (C.componentDomain p).surface z v₀) =
            (D v.val).hamiltonianForm z x v₀ := by
  let A := T.affineContract hT p hp
  let S := (A.contraction.tree.domain w).surface
  let V := {v : Fin (T.edges + 1) // A.contraction.vertex v = w}
  let g (v : V) := A.gauge v.val
  let U (v : V) := {z : ℂ | (p, z) ∈ (T.affineSewingPatch hT b v.val).region}
  have hU (v : V) : U v ⊆ (T.domain v.val).surface := T.affineSewingPatch_region_subset_surface hT v.val p
  have hopen (v : V) : IsOpen {z : (T.domain v.val).surface | z.val ∈ U v} :=
    T.affineSewingPatch_openSlice hT p v.val
  have hcover : (⋃ v : V, (g v).toFun '' U v) = S := by
    change (⋃ v : V, (g v).toFun '' U v) = (A.contraction.tree.domain w).surface
    rw [← T.affineSewingPatch_fibre_cover hT p hp w]
    apply iUnion_congr
    intro v
    exact congrArg (fun f : ℂ → ℂ ↦ f '' U v) (T.affineSewingPatch_embed_eq hT v.val p hp).symm
  have hlocal (u v : V) (z : ℂ) (hz : z ∈ U u)
      (hz' : ((g u).trans (g v).symm).toFun z ∈ U v) (x : M) (v₀ : ℂ) :
      let f := (g u).trans (g v).symm
      (D v.val).hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v₀) =
        (D u.val).hamiltonianForm z x v₀ := by
    have hzD := (hU u hz).1
    dsimp only
    by_cases h : u.val = v.val
    · have hv : u = v := Subtype.ext h
      subst v
      rw [show ((g u).trans (g u).symm).toFun z = z from (g u).inverse.1 hzD,
        sameGauge_fderivWithin (g u) hzD, ContinuousLinearMap.id_apply]
    · let f := (g u).trans (g v).symm
      have ht : (T.affineSewingPatch hT b u.val).embed p z =
          (T.affineSewingPatch hT b v.val).embed p (f.toFun z) := by
        rw [T.affineSewingPatch_embed_eq hT u.val p hp, T.affineSewingPatch_embed_eq hT v.val p hp]
        exact ((g v).inverse.2 ((g u).mapsTo_closed hzD)).symm
      obtain ⟨h₁, h₂⟩ := T.affineSewingPatch_overlap_thin hT p hp h
        (u.property.trans v.property.symm) hz hz' ht
      exact hmatch u v h z h₁ h₂ x v₀
  obtain ⟨K, hK, _, hpull⟩ := glueSewingHamiltonianForm (fun v : V ↦ D v.val) S
    (fun _ h ↦ h.1) U g hU hopen hcover hlocal
  refine ⟨K, hK, ?_⟩
  intro v z
  dsimp only
  intro hz x v₀
  let C := T.affineSewingPatch hT b v.val
  have hzD := hU v hz
  have hdisc : (T.domain v.val).surface ⊆ closedDisc := fun _ h ↦ h.1
  have hd : fderivWithin ℝ (g v).toFun (T.domain v.val).surface z =
      fderivWithin ℝ (g v).toFun closedDisc z :=
    (((g v).differentiableWithinAt_closedDisc hzD.1).hasFDerivWithinAt.mono hdisc).fderivWithin
      ((T.domain v.val).uniqueDiffOn_surface z hzD)
  change K (C.embed p z) x (fderivWithin ℝ (C.embed p) (T.domain v.val).surface z v₀) = _
  rw [show C.embed p = (g v).toFun from T.affineSewingPatch_embed_eq hT v.val p hp, hd]
  exact hpull v z hz x v₀

end JainFirst.NativeInterface.V2.DomainTree
