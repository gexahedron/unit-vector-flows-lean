module

public import JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter

/-!
# The original native-strip topology and physical-map carrier

The original continuation-strip topology is induced by its compactified
physical map. Since every remaining field of a native strip is a proposition,
the map determines the strip. Its map readout is therefore a homeomorphism
onto the full native map carrier, and this identification restricts to every
predicate on that same carrier.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationLocalFullness

open Floer Analysis Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The original native topology, induced by the full compactified map.
This is the same defining expression as the accepted native topology in
`ContinuationClassLocalConstancy.Topology`. -/
@[instance_reducible]
def nativeStripTopology (D : ContinuationData form)
    (lower upper : ChordInterval → Set M) (input output : C(ChordInterval, M)) :
    TopologicalSpace (ContinuationStrip D lower upper input output) :=
  TopologicalSpace.induced
    (fun u : ContinuationStrip D lower upper input output ↦ u.map) inferInstance

omit [ProperSpace E] in
/-- Native continuation strips are determined by their literal maps. -/
theorem nativeStrip_map_injective
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)} :
    Injective (fun u : ContinuationStrip D lower upper input output ↦ u.map) := by
  intro u v h
  cases u
  cases v
  cases h
  rfl

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a : HilbertParameters)
  (lower upper : ChordInterval → Set M) (input output : C(ChordInterval, M))

/-- The physical-map readout into the full native solution carrier. -/
def nativeStripMap (u : ContinuationStrip (family.data a) lower upper input output) :
    NativeFibre family a lower upper input output := ⟨u.map, u, rfl⟩

/-- Passing from native strips to their original maps preserves exactly
the native topology, as well as all full boundary and end data. -/
def nativeStripMapHomeomorph :
    @Homeomorph (ContinuationStrip (family.data a) lower upper input output)
      (NativeFibre family a lower upper input output)
      (nativeStripTopology (family.data a) lower upper input output) inferInstance := by
  let _ := nativeStripTopology (family.data a) lower upper input output
  have hEmbedding : IsEmbedding
      (fun u : ContinuationStrip (family.data a) lower upper input output ↦ u.map) :=
    ⟨⟨rfl⟩, nativeStrip_map_injective⟩
  have hNativeEmbedding : IsEmbedding (nativeStripMap family a lower upper input output) :=
    hEmbedding.codRestrict
      ({m : C(ChordInterval × ChordInterval, M) |
        ∃ v : ContinuationStrip (family.data a) lower upper input output, v.map = m})
      (fun u ↦ ⟨u, rfl⟩)
  have hSurj : Surjective (nativeStripMap family a lower upper input output) := by
    rintro ⟨m, u, rfl⟩
    exact ⟨u, rfl⟩
  exact hNativeEmbedding.toHomeomorphOfSurjective hSurj

omit [ProperSpace E] in
/-- The homeomorphism is literally the original strip-map readout. -/
theorem nativeStripMapHomeomorph_apply
    (u : ContinuationStrip (family.data a) lower upper input output) :
    nativeStripMapHomeomorph family a lower upper input output u =
      nativeStripMap family a lower upper input output u := rfl

/-- The same topology identification restricts to every subfibre specified
by a predicate on the original native maps, including the retained index-one
predicate. No new index or class is assigned in this restriction. -/
def nativeStripSubfibreHomeomorph
    (P : NativeFibre family a lower upper input output → Prop) :
    let _ := nativeStripTopology (family.data a) lower upper input output
    {u : ContinuationStrip (family.data a) lower upper input output //
      P (nativeStripMap family a lower upper input output u)} ≃ₜ
      {m : NativeFibre family a lower upper input output // P m} := by
  let _ := nativeStripTopology (family.data a) lower upper input output
  exact (nativeStripMapHomeomorph family a lower upper input output).subtype
    (fun _ ↦ Iff.rfl)

end JainFirst.Unconditional.ContinuationLocalFullness
