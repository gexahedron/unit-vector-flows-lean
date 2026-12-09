module

public import JainFirst.NativeInterface.Coherence
import JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.Polygon
import Mathlib.Topology.Compactness.Compact

/-! Uniform compact retention in moving punctured closed surfaces and genuine sewing regions. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.Floer.PolygonDomain

variable {A : Type*} [TopologicalSpace A] {n : ℕ}

/-- A moving punctured surface is open in the parameter space times the closed disc. -/
theorem isOpen_totalSurfaceWithinClosedDisc (d : A → PolygonDomain n)
    (hd : Continuous (fun a ↦ (d a).angle)) :
    IsOpen {w : A × closedDisc | w.2.val ∈ (d w.1).surface} := by
  have hEq : {w : A × closedDisc | w.2.val ∈ (d w.1).surface} =
      ⋂ i : Fin (n + 1), {w : A × closedDisc | (d w.1).puncture i ≠ w.2.val} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i hi ↦ h.2 ⟨i,hi⟩, fun h ↦ ⟨w.2.property,fun ⟨i,hi⟩ ↦ h i hi⟩⟩
  rw [hEq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hθ : Continuous (fun w : A × closedDisc ↦ (d w.1).angle i) :=
    (continuous_apply i).comp (hd.comp continuous_fst)
  have hP : Continuous (fun w : A × closedDisc ↦ (d w.1).puncture i) :=
    Complex.continuous_exp.comp ((Complex.ofRealCLM.continuous.comp hθ).mul continuous_const)
  exact (isClosed_eq hP (continuous_subtype_val.comp continuous_snd)).isOpen_compl

end JainFirst.Floer.PolygonDomain

private theorem eventually_forall_on_compact_closedDisc {A : Type*} [TopologicalSpace A] {a₀ : A}
    {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ closedDisc) {R : A → ℂ → Prop}
    (hR : ∀ z : closedDisc, z.val ∈ K → ∀ᶠ w : A × closedDisc in 𝓝 (a₀,z), R w.1 w.2.val) :
    ∀ᶠ a in 𝓝 a₀, ∀ z ∈ K, R a z := by
  let K' : Set closedDisc := Subtype.val ⁻¹' K
  have hK' : IsCompact K' :=
    (show IsClosed (closedDisc : Set ℂ) from isClosed_closedBall).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hNear : ∀ᶠ a in 𝓝 a₀, ∀ z ∈ K', R a z.val :=
    hK'.eventually_forall_of_forall_eventually hR
  filter_upwards [hNear] with a ha
  intro z hz
  exact ha ⟨z,hD hz⟩ hz

namespace JainFirst.Floer.PolygonDomain

variable {A : Type*} [TopologicalSpace A] {n : ℕ}

/-- A compact set in one member lies in all sufficiently nearby moving surfaces. -/
theorem eventually_compact_subset_movingSurface (d : A → PolygonDomain n)
    (hd : Continuous (fun a ↦ (d a).angle)) (a₀ : A) {K : Set ℂ}
    (hK : IsCompact K) (hS : K ⊆ (d a₀).surface) :
    ∀ᶠ a in 𝓝 a₀, K ⊆ (d a).surface :=
  eventually_forall_on_compact_closedDisc hK (fun _ hz ↦ (hS hz).1)
    (fun _ hz ↦ (isOpen_totalSurfaceWithinClosedDisc d hd).mem_nhds (hS hz))

end JainFirst.Floer.PolygonDomain

namespace JainFirst.NativeInterface.SewingPatch

open Floer

variable {O : Type} {q b n m : ℕ} (C : SewingPatch O q b n m)

local notation "B" => SewingParameters q b
local notation "S" => Subtype (fun w : B × ℂ ↦ Prod.snd w ∈ PolygonDomain.surface (C.componentDomain (Prod.fst w)))

/-- A compact set retained at one parameter is retained uniformly nearby.
The neighborhood is relative to the closed source disc and includes boundary arcs. -/
theorem eventually_compact_subset_region
    (hAngle : Continuous (fun u ↦ (C.componentDomain u).angle))
    (hRegion : IsOpen {w : S | w.val ∈ C.region}) (p₀ : B)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (C.componentDomain p₀).surface)
    (hKRegion : ∀ z ∈ K, (p₀,z) ∈ C.region) :
    ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K, (p,z) ∈ C.region := by
  let V := B × closedDisc
  let W : Set V := {w | w.2.val ∈ (C.componentDomain w.1).surface}
  have hW : IsOpen W := PolygonDomain.isOpen_totalSurfaceWithinClosedDisc C.componentDomain hAngle
  let F (w : V) : B × ℂ := (w.1,w.2.val)
  have hF : Continuous F := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let f (w : W) : S := ⟨F w.val,w.property⟩
  have hf : Continuous f := (hF.comp continuous_subtype_val).subtype_mk _
  let R : Set V := Subtype.val '' (f ⁻¹' {w : S | w.val ∈ C.region})
  have hR : IsOpen R := hW.isOpenMap_subtype_val _ (hRegion.preimage hf)
  refine eventually_forall_on_compact_closedDisc hK (fun _ hz ↦ (hKS hz).1) ?_
  intro z hz
  have hZR : (p₀,z) ∈ R := ⟨⟨(p₀,z),hKS hz⟩,hKRegion z.val hz,rfl⟩
  filter_upwards [hR.mem_nhds hZR] with w hw
  obtain ⟨v,hv,rfl⟩ := hw
  exact hv

/-- Equality to the actual gauge on an open retained region identifies the
derivative used by the literal sewing pullback, even along the closed sides. -/
theorem embed_fderivWithin_eq_of_gauge
    (hRegion : IsOpen {w : S | w.val ∈ C.region}) (p : B) {z : ℂ}
    (hzS : z ∈ (C.componentDomain p).surface) (hzC : (p,z) ∈ C.region)
    (f : DiscAutomorphism) (hEq : EqOn (C.embed p) f.toFun {z | (p,z) ∈ C.region}) :
    fderivWithin ℝ (C.embed p) (C.componentDomain p).surface z =
      fderivWithin ℝ f.toFun closedDisc z := by
  let U := (C.componentDomain p).surface
  let sectionMap (x : U) : S := ⟨(p,x.val),x.property⟩
  have hV : Continuous (fun x : U ↦ (p,x.val)) := continuous_const.prodMk continuous_subtype_val
  have hF : Continuous sectionMap := hV.subtype_mk _
  have hO : IsOpen {x : U | (p,x.val) ∈ C.region} := hRegion.preimage hF
  obtain ⟨W,hW,hE⟩ := isOpen_induced_iff.mp hO
  have hZW : z ∈ W := by
    have h := Set.ext_iff.mp hE (⟨z,hzS⟩ : U)
    exact h.mpr hzC
  have hLoc : C.embed p =ᶠ[𝓝[U] z] f.toFun := by
    have hWN : ∀ᶠ x in 𝓝[U] z, x ∈ W := mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hZW)
    filter_upwards [self_mem_nhdsWithin, hWN] with x hx hX
    exact hEq ((Set.ext_iff.mp hE (⟨x,hx⟩ : U)).mp hX)
  have hDerivative := (f.differentiableWithinAt_closedDisc hzS.1).hasFDerivWithinAt.mono
    (show U ⊆ closedDisc from fun _ h ↦ h.1)
  exact (hLoc.fderivWithin_eq_of_mem hzS).trans
    (hDerivative.fderivWithin ((C.componentDomain p).uniqueDiffOn_surface z hzS))

end JainFirst.NativeInterface.SewingPatch
