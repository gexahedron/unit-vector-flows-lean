# Source-bound compiler repair: boundary graph-leaf readback

Status: exact compiler-guided source repair; replacement elaboration is pending. The complete raw compiler log has now been checked: blob `7e4930035c18ffafcd055dd422acf2b7c716f144`, source checkpoint `c58a8a9bd1c50dc528fb22f5d52eb2b5f556c165`, run48571171949/job149239307411. It confirms the sole primary lower-readback error at166:4 and the cascading lower axiom guard; the upper wrapper reports no primary error. OriginalBoundaryAttachmentFill compiled clean in14 seconds in this run. No fresh phase ran.

File: `JainFirst/Unconditional/ContinuationLevelClass/NativeBoundaryGraphLeafExcision.lean`.
Old blob: `2ac996f2e0d28201c75ff5bb285bfbc96529e80e`.
New blob: `e18379f63a861119900914107f76db1fb4031344`.

The only change is the direct import:

```lean
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam
```

All public theorem types, every proof body, options and axiom guards are byte-identical. Mechanically deleting that one new import reconstructs the complete old file.

The observed lower-readback failure at line166 is an rfl comparison between the literal strip pullback evaluated at the genuine lower affine chart and the compact-square map evaluated at lowerSeamSquareRead. The defining module declares lowerSeamSquareRead in a public non-exposed section; a transitive public import does not expose its body to this consumer. Its exact definition is the pair of stripParameter and chordParameter applied to the real and imaginary parts of the same lower affine chart. The stripMap body uses the identical pair of compactification clocks.

The previously clean NativeBoundaryDiscLeaf blob `852a8999a67929d458d4749c597bbb7bb15b274d` has the same readback proof and already directly imports all of this same defining module. The new import therefore restores the identical definition visibility in the new graph-leaf wrapper; it does not change the map, orientation, labels, convergence, excision data or integral class identity. The upper readout definition is already exposed by its original defining module, so no additional upper import is added.

Checked defining source: `JainFirst/Floer/NativeStripBoundaryScaleRectangularSeam.lean`, blob `b4c1cb6e7c4793f3095301bd7503e048f1aee742`; `Floer/StripDomain.lean` supplies the exact stripMap definition. No suppression, new assumption or theorem-body workaround is used.
