module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredParentGuard
public import JainFirst.Floer.AffineCenteredSourceRegions
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredParentGuard
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.Floer.AffineCenteredSourceRegions
import all JainFirst.NativeInterface.Coherence

/-! The prepared centered collar inequalities on the signed moving source.
Their positive restriction is exactly the centered cut used for the
Hamiltonian gluing. -/

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (R : ∀ u : Fin T.bodyCount → ℝ,
    (T.withComponentDomains (T.bodyDomains hT u)).AffineTreeEndRadii
      (withComponentDomains_valid hT (T.bodyDomains hT u)))

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "bodies" => (T.bodyDomains hT ∘ Prod.snd)
local notation "U" => (T.withComponentDomains ∘ bodies)
local notation "hU" => (fun p : Param ↦ withComponentDomains_valid hT (bodies p))

/-- All distances are measured in the original component frames. The
inequalities are strict and make sense at signed parameters. -/
def normalizedCenteredPhysicalTests (v : Fin (T.edges+1)) (p : Param) (z : ℂ) : Prop :=
  (∀ e : Fin T.edges, e.succ = v →
    (U p).edgeDilation (hU p) p.1 e *
      ‖outputHalfPlaneCoordinate (bodies p e.succ) z -
        (finiteCoordinate (bodies p e.succ) ((U p).affineFirstInput (hU p) e.succ) : ℂ)‖ <
      (U p).affineEdgeOuterRadius (hU p) (R p.2) e) ∧
  (∀ e : Fin T.edges, T.parent e = v →
    (U p).edgeDilation (hU p) p.1 e * (R p.2 e.succ).output <
      ‖outputHalfPlaneCoordinate (bodies p (T.parent e)) z -
        (finiteCoordinate (bodies p (T.parent e)) (T.slot e) : ℂ)‖)

theorem normalizedCenteredPhysicalTests_iff (v : Fin (T.edges+1)) (p : Param) (z : ℂ) :
    T.normalizedCenteredPhysicalTests hT R v p z ↔
      (U p).affineCenteredSourceIncoming (hU p) (R p.2) p.1 v z ∧
      (U p).affineCenteredSourceOutgoing (hU p) (R p.2) p.1 v z := by
  apply and_congr_left
  intro _
  cases v using Fin.cases with
  | zero =>
    simp only [affineCenteredSourceIncoming, Fin.cases_zero]
    exact ⟨fun _ ↦ trivial, fun _ e he ↦ (Fin.succ_ne_zero e he).elim⟩
  | succ e =>
    simp only [affineCenteredSourceIncoming, Fin.cases_succ]
    exact ⟨fun h ↦ h e rfl, fun h f hf ↦ (Fin.succ_inj.mp hf).symm ▸ h⟩

/-- The signed physical patch combines the smooth path guard with the
prepared centered collar tests. -/
def normalizedCenteredPhysicalRegion (v : Fin (T.edges+1)) : Set (Param × ℂ) :=
  T.normalizedCenteredBaseRegion hT v ∩ {w | T.normalizedCenteredPhysicalTests hT R v w.1 w.2}

theorem normalizedCenteredPhysicalRegion_open
    (hInput : ∀ (v : Fin (T.edges+1)) (i : Fin (T.arity v)), ContDiff ℝ ∞ (fun u ↦ (R u v).input i))
    (hOutput : ∀ (v : Fin (T.edges+1)), ContDiff ℝ ∞ (fun u ↦ (R u v).output))
    (v : Fin (T.edges+1)) :
    IsOpen {w : T.affineBodySource hT v | w.val ∈ T.normalizedCenteredPhysicalRegion hT R v} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨hBase,hIn,hOut⟩ := hx
  have hw : ∀ w, 0 < T.movingAssembledWidth hT bodies Prod.fst w x.val.1 := by
    obtain ⟨_,hSmooth,_⟩ := hBase
    exact hSmooth.1
  have hBaseN := (T.normalizedCenteredBaseRegion_open hT v).mem_nhds hBase
  have hd := normalizedSewingBodies_contDiff T hT
  have hq (e : Fin T.edges) : ContDiff ℝ ∞ (fun u : Param ↦ u.1 e) :=
    (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst
  have hVal := continuous_subtype_val.continuousAt (x := x)
  have hFst := continuous_fst.continuousAt.comp hVal
  have hBody := continuous_snd.continuousAt.comp hFst
  have hW (a : Fin (T.edges+1)) (ha : a = v) :
      ContinuousAt (fun w : T.affineBodySource hT v ↦ outputHalfPlaneCoordinate (bodies w.val.1 a) w.val.2) x := by
    have hθ := (hd a).contDiffAt.comp x.val contDiff_fst.contDiffAt
    have hz : x.val.2 ∈ (bodies x.val.1 a).surface := by rw [ha]; exact x.property
    exact (contDiffAt_outputHalfPlaneCoordinate hθ contDiff_snd.contDiffAt hz).continuousAt.comp hVal
  have hFin (a : Fin (T.edges+1)) (i : Fin (T.arity a)) :
      ContinuousAt (fun w : T.affineBodySource hT v ↦ (finiteCoordinate (bodies w.val.1 a) i : ℂ)) x :=
    (continuous_ofReal.continuousAt.comp
      (((contDiffAt_finiteCoordinate (hd a).contDiffAt i).continuousAt).comp hFst))
  have hδ (e : Fin T.edges) :
      ContinuousAt (fun w : T.affineBodySource hT v ↦ (U w.val.1).edgeDilation (hU w.val.1) w.val.1.1 e) x :=
    Tendsto.comp (f := fun w : T.affineBodySource hT v ↦ w.val.1)
      (contDiffAt_movingEdgeDilation T hT bodies Prod.fst x.val.1 hd hq hw e).continuousAt hFst
  have hR (w : Fin (T.edges+1)) (i : Fin (T.arity w)) :
      ContinuousAt (fun x : T.affineBodySource hT v ↦ (R x.val.1.2 w).input i) x :=
    (hInput w i).continuous.continuousAt.comp hBody
  have hM (w : Fin (T.edges+1)) :
      ContinuousAt (fun x : T.affineBodySource hT v ↦ (R x.val.1.2 w).output) x :=
    (hOutput w).continuous.continuousAt.comp hBody
  have hInE (e : Fin T.edges) : ∀ᶠ w : T.affineBodySource hT v in 𝓝 x, e.succ = v →
      (U w.val.1).edgeDilation (hU w.val.1) w.val.1.1 e *
        ‖outputHalfPlaneCoordinate (bodies w.val.1 e.succ) w.val.2 -
          (finiteCoordinate (bodies w.val.1 e.succ) ((U w.val.1).affineFirstInput (hU w.val.1) e.succ) : ℂ)‖ <
        (U w.val.1).affineEdgeOuterRadius (hU w.val.1) (R w.val.1.2) e := by
    by_cases he : e.succ = v
    · let i := T.affineFirstInput hT e.succ
      have hDist := ((hW e.succ he).sub (hFin e.succ i)).norm
      have hI := ((hδ e).mul hDist).tendsto.eventually_lt (hR (T.parent e) (T.slot e)).tendsto (hIn e he)
      exact hI.mono fun _ hw' _ ↦ hw'
    · exact Eventually.of_forall fun _ h ↦ (he h).elim
  have hOutE (e : Fin T.edges) : ∀ᶠ w : T.affineBodySource hT v in 𝓝 x, T.parent e = v →
      (U w.val.1).edgeDilation (hU w.val.1) w.val.1.1 e *
        (R w.val.1.2 e.succ).output <
        ‖outputHalfPlaneCoordinate (bodies w.val.1 (T.parent e)) w.val.2 -
          (finiteCoordinate (bodies w.val.1 (T.parent e)) (T.slot e) : ℂ)‖ := by
    by_cases he : T.parent e = v
    · have hDist := ((hW (T.parent e) he).sub (hFin (T.parent e) (T.slot e))).norm
      exact (((hδ e).mul (hM e.succ)).tendsto.eventually_lt hDist.tendsto (hOut e he)).mono
        (fun _ hw' _ ↦ hw')
    · exact Eventually.of_forall fun _ h ↦ (he h).elim
  filter_upwards [hBaseN,eventually_all.2 hInE,eventually_all.2 hOutE] with w hB hI hO
  exact ⟨hB,hI,hO⟩

theorem normalizedCenteredPhysicalRegion_nodal (v : Fin (T.edges+1)) (p : Param)
    (hp : SewingNodal p) {z : ℂ} (hz : z ∈ (bodies p v).surface) :
    (p,z) ∈ T.normalizedCenteredPhysicalRegion hT R v := by
  refine ⟨T.normalizedCenteredBaseRegion_nodal hT v p hp hz, ?_, ?_⟩
  · intro e _
    rw [edgeDilation_zero (U p) (hU p) p.1 e (hp e), zero_mul]
    exact (R p.2 (T.parent e)).input_pos (T.slot e)
  · intro e he
    rw [edgeDilation_zero (U p) (hU p) p.1 e (hp e), zero_mul]
    have hZ : z ∈ (bodies p (T.parent e)).surface := by rw [he]; exact hz
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark _ hZ (T.slot e)))

/-- The actual normalized automorphism carries an original source point to
the normalized parent surface exactly when the raw contraction gauge lands
on the raw punctured parent. -/
private theorem normalizedBodyGauge_mem_parent_iff (v : Fin (T.edges+1)) (p : Param)
    (hp : SewingPositive p) {z : ℂ} (hz : z ∈ (bodies p v).surface) :
    (T.affineNormalizedBodyGauge hT v p hp).toFun z ∈ (T.affineNormalizedBodyParent hT p).val.surface ↔
      (((U p).affineContract (hU p) p (fun e ↦ (hp e).le)).gauge v).toFun z ∈
        ((U p).affineParentDomain (hU p) p hp).surface := by
  let D := T.affineBodyPositiveDomain hT p hp
  let h := T.sewnArity_stable hT
  let N := stableNormalizer h D
  let y := (((U p).affineContract (hU p) p (fun e ↦ (hp e).le)).gauge v).toFun z
  have hY : y ∈ closedDisc := (((U p).affineContract (hU p) p (fun e ↦ (hp e).le)).gauge v).mapsTo_closed hz.1
  rw [T.affineNormalizedBodyParent_positive hT p hp]
  have hEq : ((U p).affineParentDomain (hU p) p hp).surface = D.surface := by
    exact (TwoEdgeCorner.surface_eq_of_heq_domains (withComponentDomains_sewnArity T (bodies p))
      (affineBodyPositiveDomain_heq T hT p hp))
  rw [hEq]
  change N.toFun y ∈ (stableNormalizedDomain h D).val.surface ↔ y ∈ D.surface
  constructor
  · intro hy
    have H := (stableNormalizedDomain h D).val.mapsTo_surface_of_punctures
      N.symm (stableNormalizer_inv_puncture h D) hy
    change N.invFun (N.toFun y) ∈ _ at H
    rwa [N.inverse.1 hY] at H
  · intro hy
    exact D.mapsTo_surface_of_punctures N (stableNormalizer_puncture h D) hy

/-- Positive signed regions realize exactly the centered source on the
actual raw parent, with the same component and the same cut radius. -/
theorem normalizedCenteredPhysicalRegion_positive (v : Fin (T.edges+1)) (p : Param)
    (hp : SewingPositive p)
    (hBound : ∀ e, (U p).edgeDilation (hU p) p.1 e * (R p.2 e.succ).output <
      (U p).affineEdgeOuterRadius (hU p) (R p.2) e) (z : ℂ) :
    (p,z) ∈ T.normalizedCenteredPhysicalRegion hT R v ↔
      z ∈ ((U p).affineCenteredCutFamily (hU p) (R p.2) p hp hBound).region v := by
  change ((p,z) ∈ T.normalizedCenteredBaseRegion hT v ∧ T.normalizedCenteredPhysicalTests hT R v p z) ↔ _
  rw [T.normalizedCenteredBaseRegion_positive hT v p hp z,
    T.normalizedCenteredPhysicalTests_iff hT R v p z,
    (U p).affineCenteredCutFamily_centeredSource_iff (hU p) (R p.2) p hp hBound v z,
    and_assoc]
  apply and_congr_right
  intro hz
  have hE : T.rawNormalizedPathEmbed hT bodies Prod.fst v p z =
      (T.affineNormalizedBodyGauge hT v p hp).toFun z :=
    T.rawNormalizedPathEmbed_positive hT v p hp hz
  exact and_congr (Iff.trans (by rw [hE]) (T.normalizedBodyGauge_mem_parent_iff hT v p hp hz)) Iff.rfl

end JainFirst.NativeInterface.V2.DomainTree
