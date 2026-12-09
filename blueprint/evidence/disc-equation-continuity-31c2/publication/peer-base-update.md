# Preserve the newer peer graph before publication

The accepted Lean proof and original compiler run are unchanged. Its historical source-preserving merge remains `2463501c08a95b1ba2d8067b14a89b9724250902`.

The metadata baseline is now `afc5284228b0c3911280656a87c79dc78b24cc40`, tree `a83bf9a628decdf52f709f122765aca9c9d1d3c9`. A peer promoted the boundary-traces action, added six prerequisite arrows and updated the frozen inputs. The accompanying independent compatibility report verifies that our original action, prerequisites and claim are unchanged, all existing Lean/configuration/control/paper bytes are preserved, and the new graph has 791 nodes, 2,338 edges and counts 600 proved / 186 open / 5 conditional. Our one-node promotion must retain this graph and produce 601 / 185 / 5. The producer, reviewer and receipts distinguish this metadata baseline from the historical proof merge.

The first publication workflow registration, run `48218025119`, attempt 1, failed with no jobs, check runs or artifacts. No metadata producer, builder, reviewer or push ran, and that attempt supplies no acceptance. Exact official API responses are preserved in `failed-registration-48218025119/`. Its source remains in commit `c92c87d03c15a28fb2a09603912e38cf18073442`.

Independent source review found an invalid job-level use of the `runner` context. GitHub's [context-availability table](https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#context-availability) excludes `runner` from job-level `env` and permits it in step `env` and `with`. The replacement places the temporary-directory setting in a permitted scope. No official detailed failure annotation was exposed; the source defect and the observed zero-job failure are recorded separately.

The new bootstrap retains the failed setup as an ancestor, preserving its history through a normal branch advance. Its tree omits the three obsolete setup tools so the replacement seed adds exactly the three freshly reviewed versions. All accepted evidence bytes remain unchanged.
