module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.SameFibreSplit
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.Main
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.Seed
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.Main

/-!
# The diagonal split transfer: closing theorems (coordinator)

The packages of `Diagonal/Assembly.lean` are proved: S (`Planes.sameFibreSplit`), T (`Transport.endFrameTransport`),
FJ at the seed (`Fredholm.seedJointFredholm`), MC at the seed and for the members (`Correspondence.seedCorrespondence`,
`Correspondence.memberCorrespondence`). Hence:

* `diagonalTransfer : DiagonalTransfer …` — the transfer over the Cayley seed families, with no hypothesis;
* `endsDiagonalTransfer_of_jointFredholm` — for any parameterized end data with the common height Hamiltonian and any
  admissible families over them, the transfer follows from the joint Fredholm window alone;
* `memberDiagonalTransfer_of_jointFredholm` — the transfer re-typed to the end family, from the one package that is
  not proved for the members: the joint Fredholm window over `(p, b)` (`MemberJointFredholm`, the re-typed
  `all-strip-fredholm`).

Nothing is claimed here about the members of the end family beyond that implication.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local instance diagonalClosingFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance diagonalClosingVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance diagonalClosingSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "W'" => bufferedWindow W

local instance diagonalClosingRestManifold : IsManifold (sphereProductModel RD) ∞ (RD → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : RD ↦ 𝓡 2) (M := fun _ : RD ↦ UnitSphere)

local instance diagonalClosingTraceCharted : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance diagonalClosingTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **Package S at the model types of every stage and end** (the form the assemblies consume). -/
theorem sameFibreSplit_stages (s : Finset E) (k : Fin 3) :
    SameFibreSplit RD (I₀ := IV)
      (I₁ := (IT).prod (nativeStageModel (remainingActive edge s)))
      (I₂ := nativeStageModel (endIndex edge s k).1) (N₀ := V → TrineLevel)
      (N₁ := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
      (N₂ := NativeStageCarrier (endIndex edge s k).1) :=
  Planes.sameFibreSplit RD

/-- **The diagonal split transfer for one family of end data, from its joint Fredholm window and its
correspondence.** The packages S and T are proved, so `EndsDiagonalTransfer` needs only the two packages that depend on
the families. -/
theorem endsDiagonalTransfer_of_fredholm_correspondence (a : Dart E → Vec3) {Λ : Type}
    (ends : Λ → Finset E × Bool → StripData (sphereProductForm (Dart E)))
    (Fam : ∀ (p : Λ) (s : Finset E),
      Family RD W' (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im)))
    (hJ : EndsJointFredholm G φ edge hRef upper hUpper hR W a ends Fam)
    (hC : EndsCorrespondence G φ edge hRef upper hUpper hR W a ends Fam) :
    EndsDiagonalTransfer G φ edge hRef upper hUpper hR W a ends Fam :=
  endsDiagonalTransfer_of_packages G φ edge hRef upper hUpper hR W
    (fun s k ↦ sameFibreSplit_stages edge hR s k) (Transport.endFrameTransport G φ edge hR) a ends Fam hJ hC

/-- **The diagonal split transfer over the Cayley seed families** (the compiled
`CylindricalRegularity.DiagonalTransfer`), with no hypothesis. -/
theorem diagonalTransfer : DiagonalTransfer G φ edge hRef upper hUpper hR W :=
  diagonalTransfer_of_packages G φ edge hRef upper hUpper hR W
    (fun s k ↦ sameFibreSplit_stages edge hR s k) (Transport.endFrameTransport G φ edge hR)
    (Fredholm.seedJointFredholm G φ edge hRef upper hUpper hR W)
    (Correspondence.seedCorrespondence G φ edge hRef upper hUpper hR W)

/-- **The diagonal split transfer re-typed to the end family, from the joint Fredholm window of the members** (the
re-typed `all-strip-fredholm`, the one package not proved for the members). -/
theorem memberDiagonalTransfer_of_jointFredholm
    (hJ : MemberJointFredholm G φ edge hRef upper hUpper hR W) :
    MemberDiagonalTransfer G φ edge hRef upper hUpper hR W :=
  memberDiagonalTransfer_of_packages G φ edge hRef upper hUpper hR W
    (fun s k ↦ sameFibreSplit_stages edge hR s k) (Transport.endFrameTransport G φ edge hR) hJ
    (Correspondence.memberCorrespondence G φ edge hRef upper hUpper hR W)

end JainFirst.Unconditional.CylindricalRegularity.Diagonal
