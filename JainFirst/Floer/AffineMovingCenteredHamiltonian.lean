module

public import JainFirst.Floer.AffineBodyTransportedHamiltonian
public import JainFirst.Floer.AffineCompressedBodyParameters
public import JainFirst.Floer.AffineCenteredAdditiveRestrictions
public import JainFirst.Floer.AffineMovingPreparedHamiltonians
import all JainFirst.Floer.AffineBodyTransportedHamiltonian
import all JainFirst.Floer.AffineMarginHamiltonianGluing
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.AffineTreeAdditiveHamiltonian
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.Coherence

/-! The explicit centered Hamiltonian on the positive affine family with moving bodies. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (T : DomainTree O) (hT : T.Valid)

local notation "Body" => Fin T.bodyCount → ℝ
local notation "B" => SewingParameters T.edges T.bodyCount
local notation "U" => fun u : Body ↦ T.withComponentDomains (T.bodyDomains hT u)
local notation "hU" => fun u : Body ↦ withComponentDomains_valid hT (T.bodyDomains hT u)
local notation "Q" => ModelWithCorners.prod (𝓘(ℝ,B)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)
local notation "Qᵦ" => ModelWithCorners.prod (𝓘(ℝ,Body)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)

variable (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

def affineBodyPreparedPolygonData (u : Body) (v : Fin (T.edges + 1)) :
    PolygonData (T.bodyDomains hT u v) form :=
  (T.affineBodyEndRadii hT u v).polygonData (P v) J hJ

local notation "D" => T.affineBodyPreparedPolygonData hT P J hJ
local notation "q" => T.affineBodyCompressedParameters hT

omit [IsManifold I ∞ M] in
private theorem liftBodyForm_smooth {n : ℕ} {d : Body → Domain n}
    {F : Body → ℂ → M → ℂ →L[ℝ] ℝ} (w : ℂ)
    (h : ContMDiffOn Qᵦ 𝓘(ℝ) ∞ (fun p : Body × ℂ × M ↦ F p.1 p.2.1 p.2.2 w)
      {p | p.2.1 ∈ (d p.1).surface}) :
    ContMDiffOn Q 𝓘(ℝ) ∞ (fun p : B × ℂ × M ↦ F p.1.2 p.2.1 p.2.2 w)
      {p | p.2.1 ∈ (d p.1.2).surface} := by
  let G (p : B × ℂ × M) : Body × ℂ × M := (p.1.2,p.2)
  have hS : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,Body) ∞ (Prod.snd : B → Body) := contDiff_snd.contMDiff
  have hG : ContMDiff Q Qᵦ ∞ G := (hS.comp contMDiff_fst).prodMk contMDiff_snd
  exact h.comp hG.contMDiffOn (fun _ hp ↦ hp)

private theorem preparedBodyForm_smooth (v : Fin (T.edges + 1)) (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ (D p.1.2 v).hamiltonianForm p.2.1 p.2.2 w)
      {p | p.2.1 ∈ (T.bodyDomains hT p.1.2 v).surface} := by
  apply T.liftBodyForm_smooth (I := I) (d := fun u ↦ T.bodyDomains hT u v)
    (F := fun u z x ↦ (D u v).hamiltonianForm z x) w
  let R (u : Body) : AffineEndRadii (T.bodyDomains hT u v) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 v)) :=
    T.affineBodyEndRadii hT u v
  have hR (i : Fin (T.arity v)) : ContDiff ℝ ∞ (fun u ↦ (R u).input i) :=
    T.affineBodyEndRadii_input_contDiff hT v i
  have h := AffineEndRadii.preparedForm_family_smooth R (T.bodyDomains_angle_contDiff hT v) hR (P v) w
  refine h.congr fun p _ ↦ ?_
  rw [affineBodyPreparedPolygonData, AffineEndRadii.polygonData_form]

private theorem neckBodyForm_smooth (e : Fin T.edges) (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ ((U p.1.2).affineRootNeckData P e).hamiltonianForm p.2.1 p.2.2 w)
      {p | p.2.1 ∈ (T.bodyDomains hT p.1.2 (T.parent e)).surface} := by
  apply T.liftBodyForm_smooth (I := I) (d := fun u ↦ T.bodyDomains hT u (T.parent e))
    (F := fun u z x ↦ ((U u).affineRootNeckData P e).hamiltonianForm z x) w
  have h := affineNeckCovector_family_smooth (T.bodyDomains_angle_contDiff hT (T.parent e))
    (P (T.parent e) (T.slot e).succ) (T.slot e) w
  refine h.congr fun p _ ↦ ?_
  rw [affineRootNeckData, neckPolygonData_form]
  rfl

/-- The same explicit affine sum evaluated at the actual moving marked bodies. -/
def affineBodyAdditiveHamiltonianForm (p : B) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (U p.2).affineTreeAdditiveHamiltonianForm (hU p.2) (D p.2) P p z x

theorem affineBodyAdditiveHamiltonianForm_smooth (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ T.affineBodyAdditiveHamiltonianForm hT P J hJ p.1 p.2.1 p.2.2 w)
      {p | (p.1,p.2.1) ∈ T.affineBodyRawPositiveSurface hT} := by
  let S : Set (B × ℂ × M) := {p | (p.1,p.2.1) ∈ T.affineBodyRawPositiveSurface hT}
  let F (v : Fin (T.edges + 1)) (p : B × ℂ × M) :=
    T.affineBodyTransportedForm hT v (fun u ↦ D u v) p.1 p.2.1 p.2.2 w
  let d (e : Fin T.edges) (u : Body) := affineNeckDomain (T.bodyDomains hT u (T.parent e)) (T.slot e)
  let C (e : Fin T.edges) (u : Body) : PolygonData (d e u) form := (U u).affineRootNeckData P e
  let N (e : Fin T.edges) (p : B × ℂ × M) :=
    T.affineBodyTransportedForm hT (T.parent e) (C e) p.1 p.2.1 p.2.2 w
  have hF : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ ∑ v, F v p) S :=
    contMDiffOn_finsetSum fun v _ ↦ T.affineBodyTransportedForm_smooth hT v (fun u ↦ D u v)
      (T.preparedBodyForm_smooth hT P J hJ v) w
  have hN : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ ∑ e, N e p) S :=
    contMDiffOn_finsetSum fun e _ ↦ T.affineBodyTransportedForm_smooth hT (T.parent e) (C e)
      (T.neckBodyForm_smooth hT P e) w
  simp only [affineBodyAdditiveHamiltonianForm, affineTreeAdditiveHamiltonianForm, sub_apply, sum_apply]
  change ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ (∑ v, F v p) - ∑ e, N e p) S
  exact hF.sub hN

/-- The actual additive form at the compressed physical parameter of the moving chart. -/
def compressedBodyAdditiveHamiltonianForm (p : B) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  T.affineBodyAdditiveHamiltonianForm hT P J hJ (q p) z x

set_option maxHeartbeats 900000 in
theorem compressedBodyAdditiveHamiltonianForm_smooth (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ T.compressedBodyAdditiveHamiltonianForm hT P J hJ p.1 p.2.1 p.2.2 w)
      {p | (q p.1,p.2.1) ∈ T.affineBodyRawPositiveSurface hT} := by
  let F (p : B × ℂ × M) : B × ℂ × M := (q p.1,p.2)
  have hF : ContMDiff Q Q ∞ F :=
    ((T.affineBodyCompressedParameters_contDiff hT).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  change ContMDiffOn Q 𝓘(ℝ) ∞
    ((fun p : B × ℂ × M ↦ T.affineBodyAdditiveHamiltonianForm hT P J hJ p.1 p.2.1 p.2.2 w) ∘ F) _
  exact (T.affineBodyAdditiveHamiltonianForm_smooth hT P J hJ w).comp hF.contMDiffOn (fun _ hp ↦ hp)

/-- Exact pullback on every actual centered source region of the moving parent. -/
theorem compressedBodyAdditiveHamiltonianForm_pullback
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) {z : ℂ} :
    let r := q p
    let hq := T.affineBodyCompressedParameters_positive hT p hp
    let R := T.affineBodyEndRadii hT p.2
    let A := (U p.2).affineContract (hU p.2) r (fun e ↦ (hq e).le)
    let C := (U p.2).affineCenteredCutFamily (hU p.2) R r hq
      (T.affineBodyCompressedParameters_inner_lt_outer hT p hp)
    z ∈ C.region v → ∀ x w,
      T.compressedBodyAdditiveHamiltonianForm hT P J hJ p ((A.gauge v).toFun z) x
        (fderivWithin ℝ (A.gauge v).toFun closedDisc z w) = (D p.2 v).hamiltonianForm z x w := by
  intro r hq R A C hz x w
  have h := (U p.2).affineTreeAdditiveHamiltonianForm_centeredPullback (hU p.2) R P J hJ r hq
    (T.affineBodyCompressedParameters_inner_lt_outer hT p hp) hPair v hz x w
  have hBody : r.2 = p.2 := T.affineBodyCompressedParameters_body hT p
  change T.affineBodyAdditiveHamiltonianForm hT P J hJ r ((A.gauge v).toFun z) x
    (fderivWithin ℝ (A.gauge v).toFun closedDisc z w) = _
  rw [affineBodyAdditiveHamiltonianForm, hBody]
  exact h

end JainFirst.NativeInterface.V2.DomainTree
