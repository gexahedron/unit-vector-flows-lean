module

public import JainFirst.Unconditional.NativeLimitUniqueness.StripUniqueness
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.FibreReadback
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.OneLevelReadback
public import JainFirst.Unconditional.NativeStripConvergence.FaceReading
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Floer.GeometricCounts

/-!
# U1–U3 on the designated native assignments

These statements concern the published `interiorBuilding` and
`positiveFaceBuilding` of the original full-chord native carriers. They all
use one unchanged sequence of configurations. The physical comparison is
transported back through the published unary configuration homeomorphism;
no Hausdorffness, auxiliary extraction, or new uniqueness premise is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.UnaryStrip NativeInterface.V2 StripCompactness
  Extraction NativeStripConvergence NativeInteriorLimitIdentity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O} {input output : D.Generators a b}

local notation "X" => (![a,b] : Fin 2 → O)
local notation "x" => unaryInputs D a b input
local notation "U" => D.Configurations X x output

variable (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J)
  (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
  (hMass : CompactMassReadback (D.pairData a b) (L a) (L b)) (hab : a ≠ b)

include hTP hData hMass hab

/-- **U1 on native interiors.** Two designated interior buildings approached
by the same original configurations have the same original moduli point. -/
theorem interior_fullConverges_unique
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (u : ℕ → U) (p q : D.Moduli X x output)
    (hp : FullConverges D J X x output u (interiorBuilding D J hU Nat.one_pos p))
    (hq : FullConverges D J X x output u (interiorBuilding D J hU Nat.one_pos q)) : p = q := by
  rw [interiorBuilding_eq_singleLevel] at hp hq
  obtain ⟨c,hP,hE,_⟩ := oneLevelFullConverges_native_body_energy_class hTP hU hData u
    (orbitRep D p) (Or.inl hab) hp
  obtain ⟨c',hQ,_,_⟩ := oneLevelFullConverges_native_body_energy_class hTP hU hData u
    (orbitRep D q) (Or.inl hab) hq
  have h := single_reading_unique hMass
    (fun n ↦ (unaryConfigurationStrip D a b input output hData (u n)).val)
    (unaryConfigurationStrip D a b input output hData (orbitRep D p))
    (unaryConfigurationStrip D a b input output hData (orbitRep D q)) c c' hP hQ hE
  rw [stripPoint_unaryConfigurationStrip hData input output d hLa hLb,
    stripPoint_unaryConfigurationStrip hData input output d hLa hLb,
    moduliPoint_orbitRep,moduliPoint_orbitRep] at h
  exact (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).injective h.symm

/-- **U2 on the exact native assignments.** One unchanged sequence cannot
approach both a designated interior and a designated positive broken face. -/
theorem not_interior_and_positive_fullConverges
    (u : ℕ → U) (p : D.Moduli X x output)
    (f : Floer.V2.PositiveBroken D X x output)
    (hp : FullConverges D J X x output u (interiorBuilding D J hU Nat.one_pos p))
    (hf : FullConverges D J X x output u (positiveFaceBuilding D J X x output hU f)) : False := by
  obtain ⟨mid,r,s,rfl⟩ := exists_unaryFace f
  rw [interiorBuilding_eq_singleLevel] at hp
  obtain ⟨c,hP,hE,_⟩ := oneLevelFullConverges_native_body_energy_class hTP hU hData u
    (orbitRep D p) (Or.inl hab) hp
  have hB := stripBrokenConverges_of_fullConverges_unaryFace_orbitRep hData hTP hU
    mid r s u (Or.inl hab) hf
  exact not_single_and_broken_readings hMass
    (fun n ↦ (unaryConfigurationStrip D a b input output hData (u n)).val)
    (unaryConfigurationStrip D a b input output hData (orbitRep D p)).val
    (unaryConfigurationStrip D a b mid output hData (orbitRep D (rigidPoint D _ _ _ s))).val
    (unaryConfigurationStrip D a b input mid hData (orbitRep D (rigidPoint D _ _ _ r))).val c
    (unaryConfigurationStrip D a b mid output hData (orbitRep D (rigidPoint D _ _ _ s))).property
    (unaryConfigurationStrip D a b input mid hData (orbitRep D (rigidPoint D _ _ _ r))).property
    hP hE hB

/-- **U3 on native positive faces.** The actual full intermediate chord and
both original rigid quotient points agree, hence the designated ordered face
itself agrees. No quotient by another face symmetry is introduced. -/
theorem positive_fullConverges_unique
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (u : ℕ → U) (f g : Floer.V2.PositiveBroken D X x output)
    (hf : FullConverges D J X x output u (positiveFaceBuilding D J X x output hU f))
    (hg : FullConverges D J X x output u (positiveFaceBuilding D J X x output hU g)) : f = g := by
  obtain ⟨mid,r,s,rfl⟩ := exists_unaryFace f
  obtain ⟨mid',r',s',rfl⟩ := exists_unaryFace g
  have hF := stripBrokenConverges_of_fullConverges_unaryFace_orbitRep hData hTP hU
    mid r s u (Or.inl hab) hf
  have hG := stripBrokenConverges_of_fullConverges_unaryFace_orbitRep hData hTP hU
    mid' r' s' u (Or.inl hab) hg
  obtain ⟨hmid,houter,hinner⟩ := broken_reading_quotient_unique hMass
    (fun n ↦ (unaryConfigurationStrip D a b input output hData (u n)).val)
    (unaryConfigurationStrip D a b mid output hData (orbitRep D (rigidPoint D _ _ _ s)))
    (unaryConfigurationStrip D a b input mid hData (orbitRep D (rigidPoint D _ _ _ r)))
    (unaryConfigurationStrip D a b mid' output hData (orbitRep D (rigidPoint D _ _ _ s')))
    (unaryConfigurationStrip D a b input mid' hData (orbitRep D (rigidPoint D _ _ _ r')))
    hF hG
  subst mid'
  have hs : s' = s := by
    apply Subtype.ext
    have H := (stripPoint_orbitRep hData mid output d hLa hLb s').symm.trans
      ((eq_of_heq houter).trans (stripPoint_orbitRep hData mid output d hLa hLb s))
    exact (unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb).injective H
  have hr : r' = r := by
    apply Subtype.ext
    have H := (stripPoint_orbitRep hData input mid d hLa hLb r').symm.trans
      ((eq_of_heq hinner).trans (stripPoint_orbitRep hData input mid d hLa hLb r))
    exact (unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb).injective H
  subst r' s'
  rfl

end JainFirst.Unconditional.NativeLimitUniqueness
