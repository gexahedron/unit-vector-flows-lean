module

public import JainFirst.Pairwise.NativeHeightTorusCoordinates
public import JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.NativeInterface.V2.DiscEndpoints

/-!
# Original quotient topology under native height-torus coordinates

The coordinate transports are continuous in the actual compact-open
map-and-mark topology and hence in its original conformal quotient.
The classwise evaluation correspondence is therefore a homeomorphism,
not merely an equality of finite cardinalities.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeHeightTorus

open Floer Floer.V4 TrineAmbient NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxErrors 1

local notation "J₀" => triangleProductStructure
local notation "J₃" => potentialProductStructure (Fin 3)
local notation "φ" => Native.BlockG.triangleCoordinates

/-- The boundary correspondence is the original subspace homeomorphism. -/
def boundaryHomeomorph : globalEquators ≃ₜ cliffordTorus (Fin 3) where
  toEquiv := boundaryEquiv
  continuous_toFun := ((φ).symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((φ).continuous.comp continuous_subtype_val).subtype_mk _

/-- Forward transport is continuous for the original maps and all marks. -/
theorem continuous_roundMarked {k : ℕ} {B : DiscClass globalEquators} :
    Continuous (roundMarked (k := k) (B := B)) := by
  have hc : Continuous (fun u : MarkedDisc J₀ k B ↦
      (u.map.val.closedMap, u.mark.toFun)) := continuous_induced_dom
  apply continuous_induced_rng.2
  exact ((ContinuousMap.continuous_postcomp
    (⟨(φ).symm, (φ).symm.continuous⟩ : C(TrineProduct, Fin 3 → UnitSphere))).comp
      hc.fst).prodMk hc.snd

/-- The inverse transport is continuous for those same original topologies. -/
theorem continuous_nestedMarked {k : ℕ} {B : DiscClass globalEquators} :
    Continuous (nestedMarked (k := k) (B := B)) := by
  have hc : Continuous (fun u : MarkedDisc J₃ k (trineNativeEquatorClassEquiv B) ↦
      (u.map.val.closedMap, u.mark.toFun)) := continuous_induced_dom
  apply continuous_induced_rng.2
  exact ((ContinuousMap.continuous_postcomp
    (⟨φ, (φ).continuous⟩ : C(Fin 3 → UnitSphere, TrineProduct))).comp hc.fst).prodMk hc.snd

/-- Descending to the actual conformal quotient preserves continuity. -/
theorem continuous_roundModuli {k : ℕ} {B : DiscClass globalEquators} :
    Continuous (roundModuli (k := k) (B := B)) := by
  change @Continuous (DiscModuli J₀ k B)
    (DiscModuli J₃ k (trineNativeEquatorClassEquiv B))
    (inferInstanceAs (TopologicalSpace (Quotient (MarkedDisc.reparametrization J₀ k B))))
    (inferInstanceAs (TopologicalSpace
      (Quotient (MarkedDisc.reparametrization J₃ k (trineNativeEquatorClassEquiv B))))) _
  exact Continuous.quotient_map' continuous_roundMarked _

theorem continuous_nestedModuli {k : ℕ} {B : DiscClass globalEquators} :
    Continuous (nestedModuli (k := k) (B := B)) := by
  change @Continuous (DiscModuli J₃ k (trineNativeEquatorClassEquiv B))
    (DiscModuli J₀ k B)
    (inferInstanceAs (TopologicalSpace
      (Quotient (MarkedDisc.reparametrization J₃ k (trineNativeEquatorClassEquiv B)))))
    (inferInstanceAs (TopologicalSpace (Quotient (MarkedDisc.reparametrization J₀ k B)))) _
  exact Continuous.quotient_map' continuous_nestedMarked _

/-- Whole original marked conformal quotients in every relative class
have their actual compact-open quotient homeomorphism. -/
def moduliHomeomorph (k : ℕ) (B : DiscClass globalEquators) :
    DiscModuli J₀ k B ≃ₜ DiscModuli J₃ k (trineNativeEquatorClassEquiv B) where
  toEquiv := moduliEquiv k B
  continuous_toFun := continuous_roundModuli
  continuous_invFun := continuous_nestedModuli

theorem moduliHomeomorph_eval {k : ℕ} (B : DiscClass globalEquators)
    (u : DiscModuli J₀ k B) (i : Fin k) :
    DiscModuli.eval i (moduliHomeomorph k B u) =
      boundaryHomeomorph (DiscModuli.eval i u) :=
  eval_roundModuli u i

/-- The native evaluation fibre carries its original quotient-subspace topology. -/
instance nestedClassFiberTopology (B : DiscClass globalEquators) (p : globalEquators) :
    TopologicalSpace (DiscEvaluationFiber J₀ B p) :=
  inferInstanceAs (TopologicalSpace {u : DiscModuli J₀ 1 B // DiscModuli.eval 0 u = p})

/-- The original round evaluation fibre carries the same quotient-subspace topology. -/
instance roundClassFiberTopology (B : DiscClass (cliffordTorus (Fin 3)))
    (p : cliffordTorus (Fin 3)) : TopologicalSpace (DiscEvaluationFiber J₃ B p) :=
  inferInstanceAs (TopologicalSpace {u : DiscModuli J₃ 1 B // DiscModuli.eval 0 u = p})

/-- Restriction to the complete classwise evaluation fibres retains
their original subspace topology and the same physical evaluation point. -/
def classFiberHomeomorph (B : DiscClass globalEquators) (p : globalEquators) :
    DiscEvaluationFiber J₀ B p ≃ₜ
      DiscEvaluationFiber J₃ (trineNativeEquatorClassEquiv B) (roundPoint p) where
  toEquiv := classFiberEquiv B p
  continuous_toFun := (continuous_roundModuli.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_nestedModuli.comp continuous_subtype_val).subtype_mk _

end JainFirst.Pairwise.NativeHeightTorus
