module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredCover
public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredTreeRealization
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches

/-! Exact coverage and corner geometry for the selected harmonic atlas. -/

open Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

/-- The selected atlas has the actual normalized tree limits, backward
coverage and partially sewn corner limits on its compressed parameters. -/
theorem affineNormalizedCenteredAtlas_treeRealization (O : Type) :
    TreePlumbingRealization (affineNormalizedCenteredAtlas O) :=
  affineNormalizedCenteredAtlasWith_treeRealization (harmonicCenteredRadiiProfile O)

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

/-- The selected harmonic patches cover the entire positive parent
surface via their actual normalized embeddings. -/
theorem affineNormalizedCenteredSewingPatch_positive_cover
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    (⋃ v, (T.affineNormalizedCenteredSewingPatch hT v).embed p ''
      {z | (p,z) ∈ (T.affineNormalizedCenteredSewingPatch hT v).region}) =
      ((T.affineNormalizedCenteredSewingPatch hT 0).parentDomain p).surface :=
  T.affineNormalizedCenteredSewingPatchWith_positive_cover hT
    (T.affineHarmonicBodyEndRadii hT) p hp

end DomainTree

end JainFirst.NativeInterface.V2
