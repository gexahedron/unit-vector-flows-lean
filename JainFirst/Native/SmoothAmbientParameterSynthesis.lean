module

public import JainFirst.Native.BlockF3SmoothDensity
import all JainFirst.Native.BlockF3SmoothDensity
import all JainFirst.StripCompatibleParameters
import all TauCeti.Analysis.Distribution.TestFunction.Banach

/-!
# A fixed separable Banach space of ambient smooth test fields

The dense parameter range consists of genuine smooth fields with prescribed
compact support. All orders of joint parameter and ambient evaluation follow
from the same weighted synthesis. No compatibility or tangent trivialization
of a physical target is used in this ambient domain.
-/

public noncomputable section

open Function Set TauCeti TauCeti.NormedContDiffMapSupportedIn TopologicalSpace Topology
open scoped ContDiff Distributions NNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (K : Compacts (ℝ × V))

def ambientSeminorms : SeminormFamily ℝ (SmoothFields K) ℕ :=
  ContDiffMapSupportedIn.seminorm ℝ (ℝ × V) (V →L[ℝ] V) ⊤ K

omit [FiniteDimensional ℝ V] in
theorem ambientWithSeminorms : WithSeminorms (ambientSeminorms K) :=
  ContDiffMapSupportedIn.withSeminorms ..

def ambientTestSequence : ℕ → SmoothFields K := by
  exact denseSeq (SmoothFields K)

def ambientBounds (k n : ℕ) : ℝ≥0 :=
  ⟨ambientSeminorms K k (ambientTestSequence K n), apply_nonneg _ _⟩

theorem ambientBound (k n : ℕ) :
    ambientSeminorms K k (ambientTestSequence K n) ≤ ambientBounds K k n := le_rfl

/-- A complete separable Banach parameter space with dense range in the full
smooth supported topology of the ambient endomorphism fields. -/
abbrev SmoothAmbientParameters :=
  SynthesisCarrier (ambientWithSeminorms K) (ambientBound K)

def smoothAmbientParameterMap : SmoothAmbientParameters K →L[ℝ] SmoothFields K :=
  synthesisCarrierMap (ambientWithSeminorms K) (ambientBound K)

theorem denseRange_smoothAmbientParameterMap :
    DenseRange (smoothAmbientParameterMap K) := by
  apply denseRange_synthesisCarrierMap
  exact (denseRange_denseSeq (SmoothFields K)).mono (fun _ h ↦ Submodule.subset_span h)

private def ambientFiniteReading (k : ℕ) :
    SmoothAmbientParameters K →L[ℝ] NormedContDiffMapSupportedIn (ℝ × V) (V →L[ℝ] V) k K :=
  (finiteReading K k).comp (smoothAmbientParameterMap K)

private theorem ambientFiniteReading_apply (k : ℕ) (a : SmoothAmbientParameters K) (q : ℝ × V) :
    ambientFiniteReading K k a q = smoothAmbientParameterMap K a q := by
  change ((ContDiffMapSupportedIn.monoCLM ℝ (smoothAmbientParameterMap K a) :
    𝓓^{(k : ℕ∞)}_{K}(ℝ × V, V →L[ℝ] V)) : ℝ × V → V →L[ℝ] V) q = _
  simp

/-- The actual evaluation of these fields is jointly smooth in the same
global Banach parameter, simultaneously at every finite derivative order. -/
theorem contDiff_smoothAmbientParameter_eval :
    ContDiff ℝ ∞ (fun q : SmoothAmbientParameters K × (ℝ × V) ↦
      smoothAmbientParameterMap K q.1 q.2) := by
  rw [contDiff_infty]
  intro k
  have h := (contDiff_supportedEval (X := ℝ × V) (F := V →L[ℝ] V) (k := k)
    (K := K)).comp (((ambientFiniteReading K k).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  simpa only [Function.comp_def, ambientFiniteReading_apply] using h

end JainFirst.Native.Slice.Block.F3
