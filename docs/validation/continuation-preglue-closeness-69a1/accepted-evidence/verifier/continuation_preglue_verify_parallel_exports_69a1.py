#!/usr/bin/env python3
"""Read-only final packet checks for the exact reviewed preglue source.

Never execute checkpoint code or Lean. Never mutate the raw packet, proof source,
controller, or blueprint. A pass reports mechanical evidence only; independent
mathematical and original-contract review is still required.
"""
import argparse
import hashlib
import json
import math
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath

PREFIX = "JainFirst.Unconditional.ContinuationPreglueCloseness."
ACTION = "continuation-maps--breaking-preglue-closeness"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
SCHEMA = "jain-lean-checkpoint-v1"
CONTRIBUTION = "ci/lean/contributions/continuation-preglue-closeness-20261210-69a1.json"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
COLLECTOR = "64f2ee9bbbf5d4f77934bc1a24d4e95b4b260663c08094fc7e00320fab5b7fd8"
ABI = "46bc52e7df9951794fac271d46a5013a"
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
MAX_PACKET = 512 * 1024**2
MAX_AUDIT = 16 * 1024**2

# These are the independently reviewed sources, including proof-only corrections.
# A later repair requires a separately reviewed source hash change.
SHORT_HASHES = {
    "EnergyExhaustion": "35b17c458894fa4d11199407641135925b6480d9f40a4f8ebc3fa4f5816996e4",
    "NativeResidual": "5824edfa9a457a653f6a5de7cda52da39f24a762e242a3c1450b928d16b01197",
    "Readings": "40288e8ead6666436d91df4a56d5ef9bb230a323d799bec307fd2e5f1e2961f5",
    "TwoLevelControl": "3c41ecb6da663175fd606908ee397a54a583e557edfa0b79f969b83008bab9a2",
    "NativeControl": "c18c3244cda0d8a658df881ef80db9897ba4f0b51d8869fde3ae6194f4df111f",
    "NormalizedControl": "0d9641902dcb058821a9469d8b3b0c440144aa91a677c512e25ec2cd8fc33552",
    "PreglueValues": "85e340a863d9b8596113fd2e22b36997060e80719d0e9ea5976f0e6ed9e84c51",
    "Windows": "d90989ccc30c8fddcf414e75b3307afaeaea1e330966555a39a7b84c834e3135",
    "NativeComparison": "490296ebde80751331974ae8216831fc2216e8499f14fb0b5af0e964d753fd16",
    "NativeConfinement": "32bb803e60962fec5a4950c69d8ed91f77d8022266f6d5221436743e26288eec",
    "CompactControl": "715103f9d1c956f41b5512a01639ef1d2476a57feeb66d29fb2a85881b313ca2",
    "MovingControl": "b6e806b36284d9a823fd0aa57c9c4caebd3929a04e1f079c8dfd1ea5840f090c",
    "PaperControl": "ddc3dc21b7a3492c3b1895c75775c7609f2c5ae8a37ece788de1d44cf82d340a",
    "NativeProperty": "fda9543b25d4ef8d1d59a96279722ddd4d1f16d27cb3855d43d519bf2ea65575",
    "Paper": "72cadf8c51dbb435a735bb4af2aab1010e0697954c4dac8088981660a93f2574",
    "OriginalConvergence": "d4a548cb825de34eaf129108646be851a10e693cee6e8bba0b0d41cc6c168926",
    "Audit": "60ec822e96fa67e74639d8fb65302599a27a819df5c06b368cdd4ac617c43b0d",
}
SOURCE_HASHES = {PREFIX + name: value for name, value in SHORT_HASHES.items()}
OWNED = sorted(SOURCE_HASHES)
AUDIT = PREFIX + "Audit"
ORIGINS = set(OWNED) - {AUDIT}
FIXED_FILES = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    ".github/workflows/lean-ci.yml": "e7254a2b37593ce3c2e9825e9a011ff8881a3cd58b003c313e8eccb0a78b0208",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}


# Exact auxiliary exports reconciled with the reviewed b10 source and its
# original fresh Audit. These rows supplement the unchanged 42 required heads.
# Every field is pinned; no generated-name or namespace exemption is used.
REVIEWED_AUXILIARY_EXPORTS = json.loads(r'''{
  "JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice.eq_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues",
    "name": "JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice.eq_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 678711252,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveFormula.eq_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues",
    "name": "JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveFormula.eq_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3598175515,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice.eq_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues",
    "name": "JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice.eq_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3500621127,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationChordMatching.slice.eq_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl",
    "name": "JainFirst.Unconditional.ContinuationChordMatching.slice.eq_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 549590658,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingConfinement._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingConfinement._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 4104105458,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingConfinement._proof_2": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingConfinement._proof_2",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 2604250785,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingConfinement._proof_3": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingConfinement._proof_3",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 2440863077,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingPreglueCloseness._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingPreglueCloseness._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 4104105458,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingPreglueCloseness._proof_2": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingPreglueCloseness._proof_2",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 1369196745,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingPreglueCloseness._proof_3": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingPreglueCloseness._proof_3",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 2440863077,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "definition",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 826697597,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "definition",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 826697597,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace_1._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace_1._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3516777675,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace._proof_1": {
    "axioms": [
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 1942008032,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace._proof_2": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace._proof_2",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3251501981,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.instIsManifoldRealProdModelWithCornersSelfSomeENatTopElemComplexVec3UnitSphereCylindricalTrace": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.instIsManifoldRealProdModelWithCornersSelfSomeENatTopElemComplexVec3UnitSphereCylindricalTrace",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3028703536,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.instIsManifoldRealProdModelWithCornersSelfSomeENatTopElemComplexVec3UnitSphereCylindricalTrace_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.instIsManifoldRealProdModelWithCornersSelfSomeENatTopElemComplexVec3UnitSphereCylindricalTrace_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 1877972060,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 2037654845,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_2": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_2",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 4104105458,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_3": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_3",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 2962118176,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_4": {
    "axioms": [
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_4",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 1942008032,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_5": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_5",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 1874584254,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_6": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement._proof_6",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3152577108,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 2037654845,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness._proof_2": {
    "axioms": [
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness._proof_2",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 1942008032,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness._proof_3": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness._proof_3",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 1874584254,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness._proof_4": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness._proof_4",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 2889364384,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.NativeBreakingConfinement._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.NativeBreakingConfinement._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 1037894431,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.NativeBreakingPreglueCloseness._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.NativeProperty",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.NativeBreakingPreglueCloseness._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3543313340,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 4104105458,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement._proof_2": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement._proof_2",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 233789878,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement._proof_3": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement._proof_3",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 621390569,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement.match_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "definition",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement.match_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3667426265,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingPreglueCloseness._proof_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "theorem",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingPreglueCloseness._proof_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 4059504998,
    "unsafe": false
  },
  "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingPreglueCloseness.match_1": {
    "axioms": [
      "Quot.sound",
      "Classical.choice",
      "propext"
    ],
    "exported": true,
    "kind": "definition",
    "module": "JainFirst.Unconditional.ContinuationPreglueCloseness.Paper",
    "name": "JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingPreglueCloseness.match_1",
    "partial": false,
    "private": false,
    "required_public": false,
    "type_fingerprint": 3667426265,
    "unsafe": false
  }
}''')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON object key")
            result[key] = value
        return result
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


def safe(name):
    if not isinstance(name, str) or not name or "\\" in name:
        return False
    path = PurePosixPath(name)
    return not path.is_absolute() and ".." not in path.parts and path.as_posix() == name and name != "."


def absolute(name):
    return isinstance(name, str) and name.startswith("/") and safe(name[1:])


def finite(value):
    return type(value) in (int, float) and math.isfinite(value)


def git(source, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=source)


def check_audit(log, audit_source):
    require(len(log) <= MAX_AUDIT, "Audit transcript exceeds reviewed bound")
    required_pattern = r'\(@([^@ ,]+), @([^@ ,]+), "([^"]+)"\)'.replace("@", chr(96))
    triples = re.findall(required_pattern, audit_source)
    required = {name: (origin, kind) for name, origin, kind in triples}
    require(len(triples) == len(required) == 42, "Wrong required public inventory")
    contracts_text = audit_source.split("let contractDefinitions : Array Name := #[", 1)[1].split("]", 1)[0]
    contract_names = re.findall(chr(96) + r"([A-Za-z0-9_.]+)", contracts_text)
    require(len(contract_names) == len(set(contract_names)) == 8, "Wrong contract inventory")
    rows = {kind: [] for kind in ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")}
    for line in log.decode("utf-8").splitlines():
        for kind in rows:
            marker = "CONTINUATION_PREGLUE_CLOSENESS_" + kind + " "
            if marker in line:
                rows[kind].append(json.loads(line.split(marker, 1)[1]))
    require(len(rows["PUBLIC"]) == 42 and len(rows["CONTRACT"]) == 8
            and len(rows["ORIGIN"]) == 16 and len(rows["TOTAL"]) == 1, "Incomplete fresh Audit transcript")
    public = {row["name"]: row for row in rows["PUBLIC"]}
    contracts = {row["name"]: row for row in rows["CONTRACT"]}
    origins = {row["module"]: row for row in rows["ORIGIN"]}
    actual = {row["name"]: row for row in rows["AXIOMS"]}
    require(len(public) == 42 and set(public) == set(required), "Public head mismatch or duplication")
    require(len(contracts) == 8 and set(contracts) == set(contract_names), "Contract body mismatch or duplication")
    require(len(origins) == 16 and set(origins) == ORIGINS, "Wrong actual origins")
    require(len(actual) == len(rows["AXIOMS"]) and actual, "Duplicate or absent actual-origin declarations")
    all_axioms = set()
    for name, row in actual.items():
        require(row["module"] in ORIGINS and row["kind"] != "axiom"
                and row["unsafe"] is False and row["partial"] is False, "Unsafe/partial/new-axiom declaration")
        require(all(type(row[key]) is bool for key in ("private", "exported", "required_public")), "Malformed declaration flags")
        require(row["private"] == name.startswith("_private."), "Private-name flag mismatch")
        require(isinstance(row["axioms"], list) and set(row["axioms"]) <= ALLOWED, "Nonstandard recursive axiom")
        all_axioms.update(row["axioms"])
        if row["required_public"]:
            require(name in required and row["exported"] and not row["private"], "Wrong required public flag")
        if row["exported"] and not row["private"]:
            require(name in required or REVIEWED_AUXILIARY_EXPORTS.get(name) == row,
                    "Unreviewed exported declaration")
    require(len(REVIEWED_AUXILIARY_EXPORTS) == 35
            and set(REVIEWED_AUXILIARY_EXPORTS).isdisjoint(required)
            and all(actual.get(name) == expected
                    for name, expected in REVIEWED_AUXILIARY_EXPORTS.items()),
            "Missing or changed reviewed auxiliary export")
    for name, row in public.items():
        require(name in actual and actual[name]["required_public"], "Public row absent from actual-origin scan")
        require((row["module"], row["kind"]) == required[name]
                and (actual[name]["module"], actual[name]["kind"]) == required[name], "Public origin/kind mismatch")
        require(row["type_fingerprint"] == actual[name]["type_fingerprint"], "Public type fingerprint mismatch")
        require(isinstance(row["type"], str) and row["type"].strip() and "\u22ef" not in row["type"]
                and isinstance(row["level_parameters"], list), "Incomplete public type")
    for name, row in contracts.items():
        require(required[name] == (row["module"], "definition"), "Wrong contract owner/kind")
        require(isinstance(row["body"], str) and row["body"].strip() and "\u22ef" not in row["body"], "Incomplete contract body")
        require(type(row["body_fingerprint"]) is int, "Missing contract fingerprint")
    def counts(members, required_members, bodies):
        values = {
            "declarations": len(members), "private": sum(r["private"] for r in members),
            "exported": sum(r["exported"] for r in members), "required_public": len(required_members),
            "contract_definitions": bodies,
        }
        for kind, plural in (("theorem", "theorems"), ("definition", "definitions"),
                             ("inductive", "inductives"), ("constructor", "constructors")):
            values["required_" + plural] = sum(v[1] == kind for v in required_members.values())
        return values
    for owner, row in origins.items():
        members = [r for r in actual.values() if r["module"] == owner]
        needed = {n: v for n, v in required.items() if v[0] == owner}
        wanted = counts(members, needed, sum(required[n][0] == owner for n in contract_names))
        require(members and all(row[k] == v for k, v in wanted.items()), "Origin counts disagree")
        require(set(row["distinct_axioms"]) == set().union(*(set(r["axioms"]) for r in members)), "Origin axiom union differs")
    total = rows["TOTAL"][0]
    wanted = counts(list(actual.values()), required, 8)
    require(total["modules"] == 16 and all(total[k] == v for k, v in wanted.items()), "Global Audit totals disagree")
    require(set(total["allowed_axioms"]) == ALLOWED and set(total["distinct_axioms"]) == all_axioms <= ALLOWED, "Global axiom union differs")
    return rows, total


def verify(evidence, source):
    manifest = read(evidence / "manifest.json")
    require(manifest["schema"] == "continuation-preglue-recovered-evidence-69a1/v1", "Wrong raw packet schema")
    require(manifest["borrowed_binaries_included"] is False and manifest["checkpoint_code_executed"] is False, "Wrong raw transport semantics")
    files = manifest["files"]
    require(isinstance(files, dict) and len(files) <= 100000, "Invalid bounded file inventory")
    actual_files = set()
    for path in evidence.rglob("*"):
        require(not path.is_symlink(), "Symlink in bounded packet")
        if path.is_file():
            actual_files.add(path.relative_to(evidence).as_posix())
    require(actual_files == set(files) | {"manifest.json"}, "Raw packet membership differs")
    total_bytes = (evidence / "manifest.json").stat().st_size
    for name, item in files.items():
        require(safe(name) and isinstance(item, dict) and HASH.fullmatch(item["sha256"]), "Invalid bounded inventory row")
        path = evidence / name
        require(path.stat().st_size == item["bytes"] and sha(path) == item["sha256"], "Bounded packet member changed")
        total_bytes += path.stat().st_size
    require(total_bytes <= MAX_PACKET, "Bounded packet too large")
    require(sha(evidence / "collector.py") == COLLECTOR, "Unreviewed collector source")
    pin = read(evidence / "collector-pin.json")
    require(pin == manifest["pin"] and pin["schema"] == "continuation-preglue-collector-pin-69a1/v1", "Collector pin differs")
    require(COMMIT.fullmatch(pin["compiled_source"]) and COMMIT.fullmatch(pin["head_sha"])
            and type(pin["run_id"]) is int and pin["run_id"] > 0
            and type(pin["attempt"]) is int and pin["attempt"] > 0 and pin["event"] == "push", "Invalid retry source/run pin")
    require(pin["compiled_source"] == pin["head_sha"], "Retry must compile its genuine pushed helper HEAD")
    require(git(source, "rev-parse", "HEAD").decode().strip() == pin["compiled_source"], "Wrong checked-out compiler source")
    spec = pin["contribution"]
    require(spec["action"] == ACTION and spec["audits"] == [AUDIT]
            and len(spec["roots"]) == 16 and set(spec["roots"]) == ORIGINS, "Not the final 16-root contribution")
    require(manifest["owned_roots"] == OWNED, "Raw packet is not the final 17-root scope")
    require(read(source / CONTRIBUTION) == spec == read(evidence / "source" / CONTRIBUTION), "Source contribution differs")
    marker = read(evidence / "checkpoint.json")
    require(marker["schema"] == SCHEMA and marker["source_commit"] == pin["compiled_source"], "Wrong original checkpoint source")
    wanted_producer = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(pin["run_id"]),
        "GITHUB_RUN_ATTEMPT": str(pin["attempt"]), "GITHUB_EVENT_NAME": pin["event"],
        "GITHUB_SHA": pin["compiled_source"], "GITHUB_WORKFLOW_SHA": pin["compiled_source"],
    }
    require(marker["producer"] == wanted_producer, "Original producer identity differs")
    inventory = marker["files_sha256"]
    require(isinstance(inventory, dict) and "checkpoint.json" not in inventory
            and len(inventory) + 1 == manifest["verified_archive_members"], "Incomplete original marker")
    require(all(safe(n) and isinstance(h, str) and HASH.fullmatch(h) for n, h in inventory.items()), "Invalid original inventory")
    identity = marker["identity"]
    require(identity["schema"] == SCHEMA and identity["platform"] == "Linux"
            and identity["architecture"] == "x86_64" and identity["compiler_sha256"] == COMPILER, "Wrong original compiler")
    require(hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32] == ABI, "Wrong compiler/configuration ABI")
    require(set(identity["configuration"]) == {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}, "Wrong configuration inventory")
    expected = {module.replace(".", "/") + ".lean": digest for module, digest in SOURCE_HASHES.items()}
    expected.update(FIXED_FILES)
    expected[CONTRIBUTION] = sha(source / CONTRIBUTION)
    for name, digest in expected.items():
        require(sha(source / name) == digest and sha(evidence / "source" / name) == digest, "Reviewed source/controller changed: " + name)
        require(hashlib.sha256(git(source, "show", pin["compiled_source"] + ":" + name)).hexdigest() == digest, "Original Git tree differs: " + name)
    require(all(identity["configuration"][name] == FIXED_FILES[name] for name in identity["configuration"]), "Configuration hash differs")
    review_scopes = {
        "source-review-frontier.md": {"EnergyExhaustion", "NativeResidual", "Readings", "NormalizedControl"},
        "source-review-paper_review.md": set(SHORT_HASHES) - {"EnergyExhaustion", "NativeResidual", "Readings", "NormalizedControl"},
    }
    review_hashes = {}
    quote = chr(96)
    pattern = r"\| " + quote + r"([^" + quote + r"]+\.lean)" + quote + r" \| " + quote + r"([0-9a-f]{64})" + quote + r" \|"
    for filename, scope in review_scopes.items():
        relative = "docs/validation/continuation-preglue-closeness-69a1/" + filename
        raw = (source / relative).read_bytes()
        require(git(source, "show", pin["compiled_source"] + ":" + relative) == raw, "Source review differs from original Git tree")
        bindings = dict(re.findall(pattern, raw.decode()))
        require(all(bindings.get(name + ".lean") == SHORT_HASHES[name] for name in scope), "Independent source review does not bind final source")
        review_hashes[filename] = sha(source / relative)
    provider = evidence / "provider"
    run_meta, jobs, artifact = read(provider / "run.json"), read(provider / "jobs.json"), read(provider / "artifact.json")
    require(run_meta["id"] == pin["run_id"] and run_meta["run_attempt"] == pin["attempt"]
            and run_meta["head_sha"] == pin["head_sha"] and run_meta["event"] == pin["event"]
            and run_meta["path"] == ".github/workflows/lean-ci.yml"
            and run_meta["status"] == "completed" and run_meta["conclusion"] == "success", "Original provider run failed or differs")
    require(artifact["id"] == manifest["artifact_id"] and artifact["digest"] == manifest["artifact_digest"]
            and artifact["expired"] is False and artifact["workflow_run"]["id"] == pin["run_id"]
            and artifact["workflow_run"]["head_sha"] == pin["head_sha"], "Original artifact binding differs")
    require(jobs["total_count"] == len(jobs["jobs"]) and jobs["jobs"], "Incomplete original job metadata")
    for job in jobs["jobs"]:
        require(job["run_id"] == pin["run_id"] and job["head_sha"] == pin["head_sha"]
                and job["run_attempt"] == pin["attempt"]
                and job["status"] == "completed" and job["conclusion"] in ("success", "skipped"), "Original job failed or differs")
    require((provider / "checkpoint.sha256").read_text().split()[0] == manifest["checkpoint_sha256"], "Original tar checksum differs")
    require(safe(manifest["selected_run"]) and re.fullmatch(r"runs/[0-9]+", manifest["selected_run"]), "Invalid selected original run")
    run = evidence / manifest["selected_run"]
    plan, summary, strict, inherited = [read(run / (name + ".json")) for name in ("plan", "summary", "strict-results", "strict-inherited")]
    require(plan["schema"] == SCHEMA and plan["source_commit"] == pin["compiled_source"]
            and plan["roots"] == OWNED and plan["audits"] == [AUDIT] and plan["whole_project"] is False
            and plan["action"] == ACTION and plan["source_sha256"] == SOURCE_HASHES, "Original plan scope/source differs")
    require(summary["schema"] == SCHEMA and summary["plan"] == plan and summary["identity"] == identity
            and summary["status"] == manifest["status"] == "strict-roots-passed-review-required"
            and summary["exit_code"] == 0 and summary["acceptance"] == "none", "Original strict run did not pass")
    require(all(finite(summary[k]) for k in ("started_unix", "finished_unix", "elapsed_seconds"))
            and summary["started_unix"] <= summary["finished_unix"] and summary["elapsed_seconds"] >= 0, "Invalid original summary times")
    for path in run.rglob("*"):
        if path.is_file():
            require(inventory.get(path.relative_to(evidence).as_posix()) == sha(path), "Original run member differs from checkpoint")
    require(strict["audits"] == [AUDIT] and len(strict["records"]) == 17
            and len({r["module"] for r in strict["records"]}) == 17
            and {r["module"] for r in strict["records"]} == set(OWNED), "Missing or duplicate fresh roots")
    require(strict["acceptance"] == "compiler-results-only-independent-audit-review-required", "Original receipt semantics changed")
    require(inherited["owned_roots"] == OWNED and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only", "Unstable or wrong inherited namespace")
    original_run = strict["records"][0]["compiler_command"][5].split("/strict/", 1)[0]
    require(absolute(original_run) and original_run.endswith("/.lean-ci/" + manifest["selected_run"]), "Wrong original strict path")
    hosted_repo = original_run.split("/.lean-ci/runs/", 1)[0]
    known = {}
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and borrowed, "Missing inherited map")
    for path, value in borrowed.items():
        require(absolute(path) and path.startswith(original_run + "/strict/"), "Borrowed path outside original strict namespace")
        relative = path.removeprefix(original_run + "/strict/")
        require(safe(relative) and (relative.startswith("JainFirst/") or relative.startswith("JainFirst.")), "Nonproject borrowed target")
        require(value["source"] == hosted_repo + "/.lake/build/lib/lean/" + relative and HASH.fullmatch(value["sha256"]), "Wrong borrowed source/digest")
        require(not any(relative.startswith(module.replace(".", "/") + ".") for module in OWNED), "Owned cached basename was borrowed")
        known[path] = value["sha256"]
    cache_hashes = {h for n, h in inventory.items() if n.startswith("cache/" + ABI + "/")}
    verified, external, borrowed_payload, metadata_only, used_borrowed = {}, {}, set(), set(), set()
    owned_edges = []
    driver = (run / "logs/fresh-driver.log").read_text()
    for row in strict["records"]:
        module, stem = row["module"], row["module"].replace(".", "/")
        require(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True
                and row["compiler_sha256"] == COMPILER and row["source_sha256"] == SOURCE_HASHES[module], "Failed or wrong-source fresh root")
        command = row["compiler_command"]
        require(isinstance(command, list) and len(command) == 9
                and command[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"]
                and command[4:] == ["-o", original_run + "/strict/" + stem + ".olean",
                                   "-i", original_run + "/strict/" + stem + ".ilean", hosted_repo + "/" + stem + ".lean"]
                and row["command"][1:] == command[1:], "Unexpected strict compiler invocation")
        require(absolute(command[0]) and row["command"][0] == hosted_repo + "/.lean-ci/toolchains/" + ABI + "/bin/lean", "Wrong compiler/gate path")
        require("+ " + " ".join(row["command"]) in driver, "Fresh invocation missing from driver")
        log_path = run / "logs" / (module + ".log")
        text = log_path.read_text()
        require(sha(log_path) == row["log_sha256"] and text in driver
                and not re.search(r"(?m)(?:^|\s)(?:error|warning):", text), "Wrong or diagnostic-bearing fresh log")
        require(set(row["outputs_sha256"]) == {"strict/" + stem + ext for ext in FACETS}, "Fresh output six-tuple incomplete")
        imports = row["imports_sha256"]
        require(isinstance(imports, dict) and imports, "Missing actual imported hashes")
        direct = set(re.findall(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
                                (source / (stem + ".lean")).read_text(), re.M)) & set(OWNED)
        seen_owned = set()
        for path, digest in imports.items():
            require(absolute(path) and isinstance(digest, str) and HASH.fullmatch(digest), "Invalid imported path/digest")
            if "/JainFirst/" in path or re.search(r"/JainFirst\.", path):
                require(known.get(path) == digest, "Project input is not inherited or earlier fresh output")
                if path in borrowed:
                    used_borrowed.add(path)
                    if path.endswith(FACETS):
                        require(digest in cache_hashes, "Borrowed compiler companion absent from authenticated cache")
                        borrowed_payload.add(path)
                    elif digest not in cache_hashes:
                        require(path.endswith((".hash", ".trace")), "Unknown unretained inherited companion")
                        metadata_only.add(path)
            else:
                require(path not in external or external[path] == digest, "External imported bytes changed")
                external[path] = digest
        for owner in OWNED:
            tail = owner.replace(".", "/")
            used = {p: d for p, d in imports.items() if any(p.endswith("/" + tail + ext) for ext in FACETS)}
            if used:
                require(owner in verified, "Owned import precedes its fresh pass")
                wanted = {original_run + "/" + p: d for p, d in verified[owner].items()}
                require(used == wanted, "Owned import substituted or lacks fresh companions")
                seen_owned.add(owner)
                owned_edges.append({"consumer": module, "import": owner, "companions": 6})
        require(direct <= seen_owned, "Missing direct owned import")
        for path, digest in row["outputs_sha256"].items():
            require(safe(path) and (run / path).stat().st_size > 0 and sha(run / path) == digest, "Owned output bytes differ")
            known[original_run + "/" + path] = digest
        verified[module] = row["outputs_sha256"]
        require(finite(row["started_unix"]) and finite(row["elapsed_seconds"]) and row["elapsed_seconds"] >= 0
                and summary["started_unix"] <= row["started_unix"] <= summary["finished_unix"], "Invalid fresh receipt times")
    require(sum(len(v) for v in verified.values()) == 102, "Wrong total fresh companion count")
    require({e["import"] for e in owned_edges if e["consumer"] == AUDIT} == ORIGINS, "Audit did not read every fresh origin")
    audit_path = run / "logs" / (AUDIT + ".log")
    audit_source = (source / (AUDIT.replace(".", "/") + ".lean")).read_text()
    audit_rows, total = check_audit(audit_path.read_bytes(), audit_source)
    result = {
        "schema": "continuation-preglue-mechanical-evidence-review-69a1/v1",
        "status": "mechanical-checks-passed-independent-review-required",
        "action": ACTION, "pin": pin, "compiled_source": pin["compiled_source"],
        "packet_manifest_sha256": sha(evidence / "manifest.json"), "packet_members": len(actual_files),
        "packet_bytes": total_bytes, "original_artifact_id": manifest["artifact_id"],
        "original_artifact_digest": manifest["artifact_digest"],
        "original_checkpoint_sha256": manifest["checkpoint_sha256"],
        "original_verified_archive_members": manifest["verified_archive_members"],
        "strict_roots": 17, "fresh_output_companions": 102, "source_sha256": SOURCE_HASHES,
        "source_review_sha256": review_hashes, "compiler_sha256": COMPILER,
        "borrowed_paths": len(borrowed), "used_borrowed_paths": len(used_borrowed),
        "borrowed_compiler_payload_paths_bound_to_cache": len(borrowed_payload),
        "ancillary_metadata_paths_bound_by_stable_receipts_only": len(metadata_only),
        "external_import_paths_consistent": len(external), "owned_import_edges": owned_edges,
        "audit_log_sha256": sha(audit_path), "audit_log_bytes": audit_path.stat().st_size,
        "audit": total, "verifier_sha256": sha(__file__),
        "checkpoint_code_executed": False, "lean_executed": False,
        "borrowed_binaries_included": False,
        "mathematical_acceptance": "separate independent original-contract and evidence judgment required",
    }
    return result, audit_rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--source", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    evidence, source, output = args.evidence.resolve(), args.source.resolve(), args.output.resolve()
    require(evidence.is_dir() and source.is_dir(), "Missing evidence or source")
    require(output != evidence and evidence not in output.parents
            and output != source and source not in output.parents, "Output must be separate from immutable inputs")
    output.mkdir(parents=True, exist_ok=False)
    try:
        result, rows = verify(evidence, source)
        (output / "review.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        (output / "audit-public-contract.json").write_text(json.dumps(
            {"audit_log_sha256": result["audit_log_sha256"], "PUBLIC": rows["PUBLIC"], "CONTRACT": rows["CONTRACT"]},
            indent=2, sort_keys=True) + "\n")
        for kind in ("PUBLIC", "CONTRACT"):
            for row in rows[kind]:
                print("VERIFIED_PREGLUE_" + kind + " " + json.dumps(row, sort_keys=True), flush=True)
        print("VERIFIED_PREGLUE_REVIEW " + json.dumps(result, sort_keys=True), flush=True)
    except Exception as error:
        failure = {"status": "failed-no-acceptance", "error": str(error), "verifier_sha256": sha(__file__)}
        (output / "review.json").write_text(json.dumps(failure, indent=2, sort_keys=True) + "\n")
        print(json.dumps(failure, sort_keys=True), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
