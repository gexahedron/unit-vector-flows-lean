# Retained state coefficient: private import and explicit zero

The actual second build reached the retained-state owner after compiling the generic bounded coefficient and framed-centre owner. Its diagnostic identifies the private stripClosed_mem_nhds helper as unavailable and leaves the pure-longitudinal coefficient calculation at the derivative applied to the pair (0, 0).

This revision explicitly imports all of JainFirst.Native.BlockF2ClosedCore, the owner of that existing helper, and gives simp the definitional equality ((0 : Jet), (0 : E)) = 0. It changes no statement, witness, hypothesis, bound, original state, coefficient formula, audit, manifest or parser. In particular, it does not assume a zero transverse derivative of the state.

Diagnostic: source 58660df2188b0ef69a0ad485ddec3510d3102bff, run 48653125738, attempt 1, job 149533596930; original incremental log SHA256 4ef70a181277c5326d0da5e16f0673d9e0f386b4ce926af5e7aeaf0e3ae8b728. This failed run did not execute the fresh-source gate or audit and is not acceptance evidence. The revised four-root package requires its own successful fresh run and full actual-origin contract review.
