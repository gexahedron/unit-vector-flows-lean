# d147 integration: three repairs compile; one owner remains at this frontier

At exact source `d14742d2698a3bfdc7d34728e03b8140388a812e`, run `48371153360` / job `148543441973`, PhysicalPullback, CompactReference and MovingReference all compiled in the incremental dependency stage. PhysicalPullback built in 4.0 seconds, CompactReference in 49 seconds, and MovingReference in 137 seconds. Their exact GitHub source hashes match the build plan manifest. These are incremental observations, not strict fresh acceptance.

The only failed owner in this run is ReferencePhase, with three errors. The first is a conversion between `stripMap (S.map 0)` and the corresponding continuous-map evaluation; the other two compare `stripMap u.map z` with the application of the continuous-map structure representing the zero-shift physical map. The complete error contexts are retained in `job.log`. The source repair remains separately assigned; this packet contains no source change.

The compatible progress cache was saved. Artifact `16315838510` is 158533 bytes, and the pack reports failed status, incomplete fresh receipts and uncorroborated audit inventory. The precise digest, source bindings, run metadata and log hash are in `failure-summary.json`. No full paper-contract acceptance or archive-content verification is claimed.
