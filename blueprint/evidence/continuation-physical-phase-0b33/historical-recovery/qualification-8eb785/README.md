# Independent qualification of the recovered original cache

The attached reproducible checker ran read-only against exact source commit `8eb785856943f7305af853048e46f201f470b0cd`. It verified the original archive inventory SHA, official compiler identity, locked package revisions, original receipt hashes, exact current sources/configuration, every producer input and all six output hashes plus compiler logs. All 3,047 available original modules qualified in a dependency-closed graph. There were no rejected or dependency-blocked candidates.

The complete contribution has 3,420 project modules in its source cone; 373 still require fresh compilation. The separate native-core audit has only 17 fresh modules with this qualified cache. This qualification did not run Lean, create symlinks, change the existing native-core namespace, or grant mathematical acceptance. Exact full file-hash records remain in the task-owned disk cache and their SHA256/size are included in summary.json. The script can reproduce them from the pinned original inventory and verified restoration.

No signed download URLs are included. Shared and peer outputs are untouched. Full contribution acceptance remains Open.
