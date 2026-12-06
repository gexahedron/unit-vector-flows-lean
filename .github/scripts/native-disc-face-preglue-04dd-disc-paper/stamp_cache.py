"""Tag only our PR-scoped checkpoint; never write the producer's cache key."""
import os
from ci_common import BUILD, SOURCE_HEAD, BASELINE, BINARY_SHA, guard, write_json
guard()
write_json(BUILD/'ci-cache-pin.json',{'schema':'native-disc-face-preglue-04dd-disc-paper-exact-source-cache/v1','source_commit':SOURCE_HEAD,'original_baseline_source':BASELINE,'compiler_sha256':BINARY_SHA,'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'scope':'Per-module receipt and full changed-source replay guards remain mandatory on restoration.'})
