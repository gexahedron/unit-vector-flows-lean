module

public import JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslations
public import JainFirst.Unconditional.NativeLimitUniqueness.StripNative
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Floer.GeometricCounts

/-!
# Strip limit uniqueness for two lifts of one native moduli sequence

The original configuration sequences may differ at every index. Their
pointwise moduli equality gives exact physical source translations, which
transport the second reading to the first physical sequence. The physical
U1–U3 theorems then identify the original native points and ordered faces.
This supplies the source-lift step needed by the literal `nativeConv`
consumer without assuming full-building source invariance.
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

variable (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J)
  (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
  (hMass : CompactMassReadback (D.pairData a b) (L a) (L b)) (hab : a ≠ b)
  (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
  (u u' : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output)
  (hpoint : ∀ n,
    moduliPoint D ![a,b] (unaryInputs D a b input) output (u n) =
      moduliPoint D ![a,b] (unaryInputs D a b input) output (u' n))

include hTP hData hMass hab d hLa hLb hpoint

/-- **U1 for two native lifts.** The same original native moduli sequence
cannot approach two different designated interior points through different
configuration representatives. -/
theorem interior_fullConverges_unique_lifts
    (p q : D.Moduli X x output)
    (hp : FullConverges D J X x output u (interiorBuilding D J hU Nat.one_pos p))
    (hq : FullConverges D J X x output u' (interiorBuilding D J hU Nat.one_pos q)) : p = q := by
  rw [interiorBuilding_eq_singleLevel] at hp hq
  obtain ⟨c,hP,hE,_⟩ := oneLevelFullConverges_native_body_energy_class hTP hU hData u
    (orbitRep D p) (Or.inl hab) hp
  obtain ⟨c',hQ,_,_⟩ := oneLevelFullConverges_native_body_energy_class hTP hU hData u'
    (orbitRep D q) (Or.inl hab) hq
  obtain ⟨t,ht⟩ := exists_source_shifts_of_moduliPoint_eq hData d hLa hLb u u' hpoint
  let w (n : ℕ) := (unaryConfigurationStrip D a b input output hData (u n)).val
  let w' (n : ℕ) := (unaryConfigurationStrip D a b input output hData (u' n)).val
  have hQ' := source_translation_compact_values w w' t ht
    (unaryConfigurationStrip D a b input output hData (orbitRep D q)).val c' hQ
  have h := single_reading_unique hMass w
    (unaryConfigurationStrip D a b input output hData (orbitRep D p))
    (unaryConfigurationStrip D a b input output hData (orbitRep D q))
    c (fun n ↦ c' n + t n) hP hQ' hE
  rw [stripPoint_unaryConfigurationStrip hData input output d hLa hLb,
    stripPoint_unaryConfigurationStrip hData input output d hLa hLb,
    moduliPoint_orbitRep,moduliPoint_orbitRep] at h
  exact (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).injective h.symm

/-- **U2 for two native lifts.** Pointwise equality of the original moduli
points suffices to exclude an interior limit against a positive broken face. -/
theorem not_interior_and_positive_fullConverges_lifts
    (p : D.Moduli X x output) (f : Floer.V2.PositiveBroken D X x output)
    (hp : FullConverges D J X x output u (interiorBuilding D J hU Nat.one_pos p))
    (hf : FullConverges D J X x output u' (positiveFaceBuilding D J X x output hU f)) : False := by
  obtain ⟨mid,r,s,rfl⟩ := exists_unaryFace f
  rw [interiorBuilding_eq_singleLevel] at hp
  obtain ⟨c,hP,hE,_⟩ := oneLevelFullConverges_native_body_energy_class hTP hU hData u
    (orbitRep D p) (Or.inl hab) hp
  have hB := stripBrokenConverges_of_fullConverges_unaryFace_orbitRep hData hTP hU
    mid r s u' (Or.inl hab) hf
  obtain ⟨t,ht⟩ := exists_source_shifts_of_moduliPoint_eq hData d hLa hLb u u' hpoint
  let w (n : ℕ) := (unaryConfigurationStrip D a b input output hData (u n)).val
  let w' (n : ℕ) := (unaryConfigurationStrip D a b input output hData (u' n)).val
  have hB' := stripBrokenConverges_source_translation w w' t ht
    (unaryConfigurationStrip D a b mid output hData (orbitRep D (rigidPoint D _ _ _ s))).val
    (unaryConfigurationStrip D a b input mid hData (orbitRep D (rigidPoint D _ _ _ r))).val hB
  exact not_single_and_broken_readings hMass w
    (unaryConfigurationStrip D a b input output hData (orbitRep D p)).val
    (unaryConfigurationStrip D a b mid output hData (orbitRep D (rigidPoint D _ _ _ s))).val
    (unaryConfigurationStrip D a b input mid hData (orbitRep D (rigidPoint D _ _ _ r))).val c
    (unaryConfigurationStrip D a b mid output hData (orbitRep D (rigidPoint D _ _ _ s))).property
    (unaryConfigurationStrip D a b input mid hData (orbitRep D (rigidPoint D _ _ _ r))).property
    hP hE hB'

/-- **U3 for two native lifts.** Both complete middle chords and both
original ordered rigid quotient points agree, even when the two convergence
witnesses use different lifts of every input moduli point. -/
theorem positive_fullConverges_unique_lifts
    (f g : Floer.V2.PositiveBroken D X x output)
    (hf : FullConverges D J X x output u (positiveFaceBuilding D J X x output hU f))
    (hg : FullConverges D J X x output u' (positiveFaceBuilding D J X x output hU g)) : f = g := by
  obtain ⟨mid,r,s,rfl⟩ := exists_unaryFace f
  obtain ⟨mid',r',s',rfl⟩ := exists_unaryFace g
  have hF := stripBrokenConverges_of_fullConverges_unaryFace_orbitRep hData hTP hU
    mid r s u (Or.inl hab) hf
  have hG := stripBrokenConverges_of_fullConverges_unaryFace_orbitRep hData hTP hU
    mid' r' s' u' (Or.inl hab) hg
  obtain ⟨t,ht⟩ := exists_source_shifts_of_moduliPoint_eq hData d hLa hLb u u' hpoint
  let w (n : ℕ) := (unaryConfigurationStrip D a b input output hData (u n)).val
  let w' (n : ℕ) := (unaryConfigurationStrip D a b input output hData (u' n)).val
  have hG' := stripBrokenConverges_source_translation w w' t ht
    (unaryConfigurationStrip D a b mid' output hData (orbitRep D (rigidPoint D _ _ _ s'))).val
    (unaryConfigurationStrip D a b input mid' hData (orbitRep D (rigidPoint D _ _ _ r'))).val hG
  obtain ⟨hmid,houter,hinner⟩ := broken_reading_quotient_unique hMass w
    (unaryConfigurationStrip D a b mid output hData (orbitRep D (rigidPoint D _ _ _ s)))
    (unaryConfigurationStrip D a b input mid hData (orbitRep D (rigidPoint D _ _ _ r)))
    (unaryConfigurationStrip D a b mid' output hData (orbitRep D (rigidPoint D _ _ _ s')))
    (unaryConfigurationStrip D a b input mid' hData (orbitRep D (rigidPoint D _ _ _ r')))
    hF hG'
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
