module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
public import JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! The selected prepared affine atlas uses the same harmonic radii in
its geometric center cuts and in their moving compression. -/

open Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

/-- The chosen homogeneous neighboring radii, evaluated on each moving body. -/
def harmonicCenteredRadiiProfile (O : Type) : AffineCenteredRadiiProfile O where
  radii T hT := T.affineHarmonicBodyEndRadii hT
  regular T hT := ⟨T.affineHarmonicBodyEndRadii_input_contDiff hT,
    T.affineHarmonicBodyEndRadii_output_contDiff hT⟩

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

/-- The actual centered patch with the selected harmonic preparation. -/
abbrev affineNormalizedCenteredSewingPatch (v : Fin (T.edges+1)) :
    SewingPatch O T.edges T.bodyCount T.sewnArity (T.arity v) :=
  T.affineNormalizedCenteredSewingPatchWith hT (T.affineHarmonicBodyEndRadii hT) v

theorem affineNormalizedCenteredSewingPatch_parent (v : Fin (T.edges+1))
    (p : SewingParameters T.edges T.bodyCount) :
    (T.affineNormalizedCenteredSewingPatch hT v).parentDomain p =
      (T.affineNormalizedBodyParent hT (T.affineHarmonicBodyCompressedParameters hT p)).val :=
  T.affineNormalizedCenteredSewingPatchWith_parent hT (T.affineHarmonicBodyEndRadii hT) v p

end DomainTree

/-- The one normalized centered atlas selected for the harmonic perturbation
preparation. -/
abbrev affineNormalizedCenteredAtlas (O : Type) :
    ∀ q b n m, Set (SewingPatch O q b n m) :=
  affineNormalizedCenteredAtlasWith (harmonicCenteredRadiiProfile O)

theorem affineNormalizedCenteredAtlas_forall {O : Type}
    (P : ∀ q b n m, SewingPatch O q b n m → Prop)
    (h : ∀ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)),
      P T.edges T.bodyCount T.sewnArity (T.arity v) (T.affineNormalizedCenteredSewingPatch hT v)) :
    ∀ q b n m C, C ∈ affineNormalizedCenteredAtlas O q b n m → P q b n m C :=
  affineNormalizedCenteredAtlasWith_forall (harmonicCenteredRadiiProfile O) P h

theorem affineNormalizedCenteredAtlas_realization (O : Type) :
    PlumbingRealization (affineNormalizedCenteredAtlas O) :=
  affineNormalizedCenteredAtlasWith_realization (harmonicCenteredRadiiProfile O)

theorem affineNormalizedCenteredAtlas_exactCoordinates (O : Type) :
    ∀ q b n m C, C ∈ affineNormalizedCenteredAtlas O q b n m → q + b = n - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters q b) (NormalizedDomain n),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧ C.parentDomain p = (e p).val) ∧
        ∀ p z, (p,z) ∈ C.region → (∀ a, 0 ≤ p.1 a) → p ∈ closure e.source :=
  affineNormalizedCenteredAtlasWith_exactCoordinates (harmonicCenteredRadiiProfile O)

end JainFirst.NativeInterface.V2
