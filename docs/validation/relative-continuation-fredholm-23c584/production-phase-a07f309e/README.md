# Supplementary Production phase diagnosis

Acceptance: none. No source theorem, audit, controller, resource limit, or status is changed by this documentation checkpoint.

The completed hosted run 48641018339/attempt 1, job 149490253983, at workflow commit 03c5ab97503f55cf6ec44ed09fef7db81dfd77dd failed on the exact a07f309ec6b9f067c4ded0562e79a5ea4f9209b4 Production source. Its complete authenticated negative output is retained at ad5f0cb926cb10515b954f0ab8cace234b19ef35. The 169,772-byte profile has SHA256 89d07d42b0299346daa68bf6044462e1d6da831b0d9fcb5e5d3f914fd969e00a.

The small aggregate-counter summary records two theorem diagnostic reports. Pinned Lean performs header elaboration before the asynchronous proof finishElab, which reports its own diagnostics in MutualDef.lean; Command.liftTermElabM also reports the outer state. The second report contains the proof-only SpatialCoefficients.background projection. Aggregate counters do not identify the individual tactic, and the asynchronous report may include inherited header counters.

## Exact supplementary experiment

The phase source differs from the actual 14,407-byte Production source (blob e2b3d49a2f36c632689d661e701c2edb4eba75b4, SHA256 40f0588cfd6340f30f9fc166834a5ff5d19e358edd36744e1285844270a85769) only by twelve diagnostic filesystem-sentinel commands and their comments. Removing them recovers the complete original source bytes. The 16,136-byte phase source has SHA256 4173326443d9bd9d6ccbf41a4c50dd3defcbd13cd0c9f31f386589fa789489ce. All mathematical statements, hypotheses, proof commands, imports, maxHeartbeats 17000000 and synthInstance.maxHeartbeats 240000 are unchanged.

The runner is the byte-identical runner preserved at 104af979607ed5c684124a347881cbb0384f4efb (SHA256 16c47a582817411c9f1416ccd82ebab504d3ee0d60bb80e13bf9ab9a713614ef). It ran one serial Lean process, -j1 -M4000 -DwarningAsError=true, with a 180-second wall bound and the pinned compiler SHA256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00. It wrote no compiled companions. The wall bound caused controlled SIGTERM (exit -15), not a reported Lean heartbeat failure or an observed OOM. Peak observed RSS was 3,115,576 KiB.

The full filesystem-sentinel map is authoritative. The runner's legacy header_marker_seen field looks for a different header-only marker and is false here; PRODUCTION_BODY_STARTED is present. Imports, context, body, reference, coefficients, background smoothness, Meta, and Fredholm completion were all reached. The actual hFred application took about seven seconds (first-observed markers 151.14 to 158.15 seconds). The remaining 22 seconds before the wall cap were spent before the next realization marker. This short remaining interval does not establish that the realization call is the bottleneck. No coefficient or operator refactor is justified as a demonstrated fix by this experiment alone.

## Diagnostic imports and limits

The supplied project and 44 package supplements are from the separately authenticated existing b048 diagnostic export, not a fresh a07 build. Repeat transport rehashed all 14,268 members and all final overlay bodies; its final receipt SHA256 is 03e494749c074506fc488c65711451013e8df7699af5db518908287270de96ad. The complete merged namespace avoids partial Mathlib/TauCeti shadowing. The compiled direct-import closure reached all 2,378 supplied modules and 8,246 retained package modules, including 320 meta/import dependencies beyond the earlier source-only closure. All 49,476 retained package companions were freshly rehashed and matched the saved original donor inventory; the bounded review and full-inventory hash are included. The original donor ZIP was not replayed. These cache and source boundaries prevent treating the local run as fresh proof acceptance.

The gzip file preserves every byte of the 102,400-byte partial compiler log, SHA256 4003ea07f099d0f0523c60be6836494ef62eeda684efb11ea246e539b83b6a31. Its gzip SHA256 is cd65531c4b02cd99b448ba14af9fcdee41bcf13a900101335f270083be50317e. The log is partial because of the controlled wall stop, not a complete theorem result.
