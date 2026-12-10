#!/usr/bin/env python3
"""Verify the original 5b52 scoped evidence and create only immutable Git blobs.

This candidate is deliberately disabled until a separately reviewed, enabled
request supplies exact successful producer/artifact/source identities and pins.
No Lean compiler or producer Python is executed. No tree, commit, ref, pull
request, workflow, source, blueprint or mathematical status is changed.
The checking logic follows the exercised D032 hosted receiver and checker.
Run --request-template to print the incomplete, disabled request template.
"""
from __future__ import annotations

import argparse
from collections import Counter
import base64
import gzip
import hashlib
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
from types import SimpleNamespace
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-energy-convergence-20261209-5b52"
WORKFLOW = ".github/workflows/continuation-energy-convergence-check-5b52.yml"
PRODUCER_HELPER = "tools/lean/continuation_energy_convergence_evidence_5b52.py"
RECEIVER_WORKFLOW = ".github/workflows/continuation-energy-convergence-receive-5b52.yml"
RECEIVER_HELPER = "tools/lean/continuation_energy_convergence_receive_5b52.py"
REQUEST = "ci/lean/continuation-energy-convergence-receive-5b52.json"
DIRECTORY = ".continuation-energy-convergence-receive-5b52"
PROOF_ANCHOR = "4e7b6fb2dd37ad18123200d8c87c4143ef2ed8a4"
ORIGINAL_BASE = "a288d3696904c763b280d842895a7d1d955650ad"
ACTION = "continuation-maps--breaking-energy-convergence"
PREFIX = "JainFirst.Unconditional.ContinuationEnergyConvergence."
AUDIT = PREFIX + "Audit"
CONTRIBUTION = "ci/lean/contributions/continuation-energy-convergence-20261209-5b52.json"
COMPANIONS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ABI = "46bc52e7df9951794fac271d46a5013a"
DONOR_RUN, DONOR_ARTIFACT = 48169698680, 16223281123
DONOR_HEAD = "8dff0128950400292d98f16e584be93e058ac31e"
DONOR_ZIP_SHA = "c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
DONOR_ZIP_BYTES = 3599096777
DONOR_TAR_SHA = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
DONOR_RECEIPT = "transport/energy-convergence-5b52-donor.json"
MAX_ZIP = 136 * 1024**2
MAX_COMPRESSED = 128 * 1024**2
MAX_PAYLOAD = 384 * 1024**2
MAX_JSON_BYTES = 8 * 1024**2
MAX_BLOB_BYTES = 8 * 1024**2
MAX_TOTAL_BLOB_BYTES = 512 * 1024**2
MAX_RECEIPT_BYTES = 1024**2
MAX_BLOB_PARTS = 128
SCHEMA = "continuation-energy-convergence-evidence-verification-5b52/v1"
REQUEST_SCHEMA = "continuation-energy-convergence-receive-request-5b52/v1"
RECEIPT_SCHEMA = "continuation-energy-convergence-blob-receipt-5b52/v1"
STATUS = "evidence-verified-review-required"
# Configured once only after validating the enabled immutable request.
BINDING, PINS = {}, {}
PROOF_HEAD, RUN_ID, ATTEMPT = None, None, None
ORIGINS = [
    "JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Family",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Paper",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Readout",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2"
]
ROOTS = sorted(ORIGINS + [AUDIT])
STATIC_PINS = {
    "JainFirst/Unconditional/ContinuationEnergyConvergence/Audit.lean": "e6d90b2d814e47a36aa17e8dfb28881d192eadbe59115e2687d9915be77c512b",
    "ci/lean/contributions/continuation-energy-convergence-20261209-5b52.json": "38e8360b20b5f46508ca77056d80cf641b78bd0e43409f5130a8950bbc0f05d0",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    ".github/workflows/lean-ci.yml": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45"
}
REQUIRED_HEADS = [
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.NegativeFamilyEnergyConvergenceFromEquation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.negativeFamilyEnergyConvergence_from_equation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.PositiveFamilyEnergyConvergenceFromEquation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.positiveFamilyEnergyConvergence_from_equation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactEnergyConvergenceFromEquation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.compactEnergyConvergence_from_equation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.MovingEnergyConvergenceFromEquation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.movingEnergyConvergence_from_equation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.PaperEnergyConvergenceFromEquation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.paperEnergyConvergence_from_equation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear_eq_boundedLength",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_ambientTameBilinear_controls",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.aestronglyMeasurable_ambientTameBilinear",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.fixedReadoutImage",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.isCompact_fixedReadoutImage",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.range_incl_tubeMap_subset_fixedReadoutImage",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.range_incl_centre_subset_fixedReadoutImage",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_uniform_framed_compact_image",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.curvature_tendstoUniformlyOn",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.curvature_integral_tendsto_of_uniformOn",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.curvature_integral_tendsto_of_locallyUniform",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.abs_bilinear_apply_le",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.abs_quadratic_sub_le",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integral_norm_mul_le_sqrt",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integrable_quadratic_of_bound",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integral_quadratic_difference_bound",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_integral_quadratic_difference",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_tameDensity_integral_difference",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.continuationDensity_eq_tameDensity",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_of_complexStructure",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_of_germ",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_continuousOn",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.twoFormBilinear",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.twoFormBilinear_apply",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.continuous_twoFormBilinear",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear_apply",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.continuousOn_ambientTameBilinear",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear_apply_inclusion",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_ambient",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.negativeFamilyEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Family",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.positiveFamilyEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Family",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.NegativeFamilyEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.PositiveFamilyEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.framed_tameEnergy_difference_tendsto",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.framed_tameEnergy_difference_tendsto_of_exactEnds",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.framed_continuationEnergy_sub_tameEnergy_tendsto",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_on_neck_tail_of_forall_sequences",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_on_neck_tail_comp_sequence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.PaperEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Paper",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.paperEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Paper",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.retainedPaperEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Paper",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.ambientLongitudinalQuadratic",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.ambient_longitudinal_eq_chart_derivative",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_ambient_quadratic_chart_bound",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_negative_preglue_quadratic_exp",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_positive_preglue_quadratic_exp",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.continuationStructure_eq_boundedLength",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_uniform_tame_tangent_domination",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integrable_tameDensity_of_longitudinal_memLp",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_uniform_longitudinal_integral_domination",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_eventually_longitudinal_square_integral_bound",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_of_translation_germ",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear_ofStripData_clock",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_autonomousAmbient",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.negative_preglue_tame_energy_tendsto",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.positive_preglue_tame_energy_tendsto",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.readout_velocity_error_le",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Readout",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_framed_velocity_error_bound",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.Readout",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.compactEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.MovingEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.movingEnergyConvergence",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.leftTruncation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.rightTruncation",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integral_leftTruncation_tendsto",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integral_rightTruncation_tendsto",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integrable_of_moving_splice",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integral_tendsto_of_moving_splice",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.velocityErrorSq",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2",
        "kind": "definition"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.velocityErrorSq_aestronglyMeasurable",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_integrated_velocity_error_bound",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_integrated_velocity_error_zero",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.lpNorm_smul_four_four_two",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.integral_sq_norm_eq_lpNorm_sq",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.inverseWeight_memLp_four",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.unweightedStripJet_lpNorm_le",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.exists_unweightedStripJet_lpNorm_le",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_unweightedStripJet_lpNorm_zero",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2",
        "kind": "theorem"
    },
    {
        "name": "JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_unweightedStripJet_sq_zero",
        "module": "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2",
        "kind": "theorem"
    }
]
CONTRACT_BODIES = [
    "JainFirst.Unconditional.ContinuationEnergyConvergence.NegativeFamilyEnergyConvergenceFromEquation",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PositiveFamilyEnergyConvergenceFromEquation",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactEnergyConvergenceFromEquation",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.MovingEnergyConvergenceFromEquation",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PaperEnergyConvergenceFromEquation",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.fixedReadoutImage",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.twoFormBilinear",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.NegativeFamilyEnergyConvergence",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PositiveFamilyEnergyConvergence",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PaperEnergyConvergence",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.ambientLongitudinalQuadratic",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactEnergyConvergence",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.MovingEnergyConvergence",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.leftTruncation",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.rightTruncation",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.velocityErrorSq"
]
NEEDS = [
    "continuation-maps--breaking-finite-energy",
    "continuation-maps--breaking-physical-jets",
    "capped-weights--continuation-coherent-class-addition",
    "continuation-energy-identity",
    "continuation-energy-identity--end-limits",
]


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def invalid_constant(value):
    raise ValueError("Non-finite JSON value: " + value)


def js(raw):
    return json.loads(raw, object_pairs_hook=unique_keys, parse_constant=invalid_constant)


def safe_path(name, absolute=False):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Invalid path")
    path = PurePosixPath(name)
    require(path.is_absolute() == absolute and str(path) == name and ".." not in path.parts,
            "Unsafe or noncanonical path: " + name)
    return path


def hex_hash(value, length=64):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value) is not None


def module_path(module):
    return module.replace(".", "/") + ".lean"


def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo, stderr=subprocess.PIPE)


def frozen(repo, commit, path):
    return git(repo, "show", commit + ":" + path)




def record(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob_sha1": hashlib.sha1(
                b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def plain_file(path):
    require(not path.is_symlink() and path.is_file()
            and stat.S_ISREG(path.stat().st_mode), "Expected a regular local file: " + str(path))


def request_template():
    """The returned placeholder is intentionally invalid for every network path."""
    pins = {path: None for path in
            [*(module_path(module) for module in ROOTS), *STATIC_PINS, PRODUCER_HELPER, WORKFLOW]}
    pins.update(STATIC_PINS)
    return {
        "schema": REQUEST_SCHEMA, "enabled": False,
        "repository": REPOSITORY, "action": ACTION, "pr_number": 195,
        "branch": BRANCH, "producer_workflow": WORKFLOW,
        "proof_head": None, "run_id": None, "attempt": None,
        "artifact_id": None, "artifact_name": None,
        "zip_bytes": None, "zip_sha256": None,
        "archive_bytes": None, "archive_sha256": None,
        "checked_source": None, "checked_base": None, "event_base": None,
        "source_pins": pins, "controller_parent": None,
        "receiver_helper_sha256": None, "receiver_workflow_sha256": None,
        "mathematical_acceptance": False,
    }


def request_guard(repo):
    path = repo / REQUEST
    plain_file(path)
    require(path.stat().st_size <= MAX_JSON_BYTES, "Oversized receiver request")
    request = js(path.read_bytes())
    require(isinstance(request, dict) and set(request) == set(request_template())
            and request.get("enabled") is True, "Missing or disabled complete reviewed request")
    expected = {"schema": REQUEST_SCHEMA, "repository": REPOSITORY, "action": ACTION,
                "pr_number": 195, "branch": BRANCH, "producer_workflow": WORKFLOW,
                "mathematical_acceptance": False}
    require(all(type(request[key]) is type(value) and request[key] == value
                for key, value in expected.items()), "Receiver request scope differs")
    for key in ("proof_head", "checked_source", "checked_base", "event_base", "controller_parent"):
        require(hex_hash(request[key], 40), "Missing exact immutable commit: " + key)
    for key in ("zip_sha256", "archive_sha256",
                "receiver_helper_sha256", "receiver_workflow_sha256"):
        require(hex_hash(request[key]), "Missing exact reviewed checksum: " + key)
    for key in ("run_id", "attempt", "artifact_id", "zip_bytes", "archive_bytes"):
        require(type(request[key]) is int and request[key] > 0, "Invalid exact identity/size: " + key)
    require(request["zip_bytes"] <= MAX_ZIP and request["archive_bytes"] <= MAX_COMPRESSED,
            "Requested original archive exceeds the fixed bound")
    require(request["artifact_name"] ==
            f'continuation-energy-convergence-check-5b52-{request["run_id"]}-{request["attempt"]}',
            "Requested artifact name differs from the exact producer")
    require(request["checked_source"] not in (request["proof_head"], request["checked_base"]),
            "Checked PR integration is conflated with a parent")
    pins = request["source_pins"]
    expected_paths = {module_path(module) for module in ROOTS} | set(STATIC_PINS) | {
        PRODUCER_HELPER, WORKFLOW}
    require(isinstance(pins, dict) and set(pins) == expected_paths and len(pins) == 30
            and all(hex_hash(value) for value in pins.values())
            and all(pins[path] == digest for path, digest in STATIC_PINS.items()),
            "Exact source/control pins are missing or the fixed audit/common gates changed")
    return request


def consumer_guard(repo, request):
    source = git(repo, "rev-parse", "HEAD").decode().strip()
    require(hex_hash(source, 40), "Invalid receiver source")
    expected = {
        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": REPOSITORY,
        "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH,
        "GITHUB_SHA": source, "GITHUB_WORKFLOW_SHA": source,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + RECEIVER_WORKFLOW + "@refs/heads/" + BRANCH,
    }
    require(all(os.environ.get(key) == value for key, value in expected.items()),
            "Receiver is outside the exact own-branch hosted context")
    require(all(re.fullmatch(r"[1-9][0-9]*", os.environ.get(key, ""))
                for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")),
            "Receiver run/attempt identity is missing")
    require(Path(__file__).resolve() == repo / RECEIVER_HELPER, "Unexpected receiver helper path")
    parents = git(repo, "rev-list", "--parents", "-n", "1", source).decode().split()
    require(parents == [source, request["controller_parent"]],
            "Activation does not have the exact single reviewed parent")
    changes = git(repo, "diff-tree", "--no-commit-id", "--name-status", "-r", "-z",
                  request["controller_parent"], source).split(b"\0")
    require(changes[-1] == b"" and len(changes) % 2 == 1,
            "Malformed activation diff")
    statuses, names = changes[:-1:2], [raw.decode() for raw in changes[1:-1:2]]
    require(all(status in (b"A", b"M") for status in statuses)
            and len(names) == len(set(names)) and REQUEST in names
            and set(names) <= {REQUEST, RECEIVER_HELPER, RECEIVER_WORKFLOW},
            "Activation changed files outside the isolated receiver controls")
    controls = {}
    for path in (REQUEST, RECEIVER_HELPER, RECEIVER_WORKFLOW):
        local = repo / path
        plain_file(local)
        raw = local.read_bytes()
        require(raw == frozen(repo, source, path), "Receiver control differs from its Git object")
        controls[path] = record(raw)
    require(controls[RECEIVER_HELPER]["sha256"] == request["receiver_helper_sha256"]
            and controls[RECEIVER_WORKFLOW]["sha256"] == request["receiver_workflow_sha256"],
            "Enabled request does not bind these exact independently reviewed controls")
    git(repo, "merge-base", "--is-ancestor", request["proof_head"], request["controller_parent"])
    return source, controls


def capture(repo, argv, path, limit):
    """Bound command output before writing; never execute downloaded content."""
    require(not path.exists(), "Refusing an existing output: " + str(path))
    process = subprocess.Popen(argv, cwd=repo, stdout=subprocess.PIPE)
    require(process.stdout is not None, "Missing child stdout")
    size = 0
    try:
        with path.open("xb") as target, process.stdout:
            while True:
                block = process.stdout.read(min(1024**2, limit - size + 1))
                if not block:
                    break
                size += len(block)
                require(size <= limit, "Command output exceeds its explicit byte budget")
                target.write(block)
        require(process.wait() == 0, "Command failed: " + argv[0])
    except BaseException:
        process.kill()
        process.wait()
        raise
    return size


def api(repo, directory, endpoint, filename):
    require(endpoint.startswith("repos/" + REPOSITORY + "/"), "API endpoint left this repository")
    path = directory / filename
    capture(repo, ["gh", "api", "--method", "GET", endpoint], path, MAX_JSON_BYTES)
    return js(path.read_bytes())


def ensure_object(repo, commit):
    require(hex_hash(commit, 40), "Invalid immutable source object")
    exists = subprocess.run(["git", "cat-file", "-e", commit + "^{commit}"],
                            cwd=repo, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if exists.returncode != 0:
        # Fetch objects only: no branch, index, checkout or FETCH_HEAD update.
        git(repo, "fetch", "--no-tags", "--no-write-fetch-head", "origin", commit)
    require(git(repo, "cat-file", "-t", commit).strip() == b"commit", "Missing source commit")


def verify_provider(args):
    run, artifact = js(args.run_json.read_bytes()), js(args.artifact_json.read_bytes())
    expected_run = {"id": RUN_ID, "run_attempt": ATTEMPT, "head_sha": PROOF_HEAD,
                    "head_branch": BRANCH, "event": "pull_request", "path": WORKFLOW,
                    "status": "completed", "conclusion": "success"}
    require(all(run.get(key) == value for key, value in expected_run.items())
            and all(run.get(key, {}).get("full_name") == REPOSITORY
                    for key in ("repository", "head_repository")),
            "Exact original provider is not the requested successful scoped run")
    require(any(row.get("number") == 195 for row in run.get("pull_requests", [])),
            "Provider run is not attached to PR195")
    expected_artifact = {"id": BINDING["artifact_id"], "name": BINDING["artifact_name"],
                         "expired": False, "size_in_bytes": BINDING["zip_bytes"],
                         "digest": "sha256:" + BINDING["zip_sha256"]}
    require(all(artifact.get(key) == value for key, value in expected_artifact.items())
            and artifact.get("workflow_run", {}).get("id") == RUN_ID
            and artifact["workflow_run"].get("head_sha") == PROOF_HEAD
            and artifact["workflow_run"].get("head_branch") == BRANCH,
            "Exact original artifact provider metadata differs from the request")
    require(args.artifact.stat().st_size == BINDING["zip_bytes"]
            and file_sha(args.artifact) == BINDING["zip_sha256"],
            "Downloaded ZIP differs from the exact original provider bytes")
    return run, artifact, BINDING["zip_sha256"]


def source_binding(args, manifest, data):
    require(manifest["schema"] == "continuation-energy-convergence-scoped-check-evidence-5b52/v1"
            and manifest["action"] == ACTION and manifest["owned_roots"] == ROOTS
            and manifest["audit_roots"] == [AUDIT]
            and manifest["proof_source_reference"] == PROOF_ANCHOR
            and manifest["acceptance"] ==
                "compiler-evidence-only-independent-axiom-and-original-contract-review-required",
            "Wrong source/action/root/acceptance scope")
    source = manifest["source_commit"]
    require(source == BINDING["checked_source"], "Manifest names a different checked integration")
    producer = manifest["producer"]
    expected = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(RUN_ID),
        "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_SHA": source, "GITHUB_WORKFLOW_SHA": source, "PR_HEAD_SHA": PROOF_HEAD,
        "PR_NUMBER": "195", "PR_HEAD_REF": BRANCH,
        "CHECKED_BASE_SHA": BINDING["checked_base"], "BASE_SHA": BINDING["event_base"],
    }
    require(all(producer.get(key) == value for key, value in expected.items()),
            "Original producer identity differs from the fixed request")
    parents = git(args.repo, "rev-list", "--parents", "-n", "1", source).decode().split()
    require(parents == [source, BINDING["checked_base"], PROOF_HEAD],
            "Artifact does not identify the exact checked two-parent PR integration")
    base = BINDING["checked_base"]
    git(args.repo, "merge-base", "--is-ancestor", BINDING["event_base"], base)
    git(args.repo, "merge-base", "--is-ancestor", PROOF_ANCHOR, PROOF_HEAD)
    for path, digest in PINS.items():
        raw = data["source/" + path]
        require(sha(raw) == digest and raw == frozen(args.repo, source, path)
                and raw == frozen(args.repo, PROOF_HEAD, path),
                "Transported source/control differs from its exact reviewed Git bytes: " + path)
    spec = js(data["source/" + CONTRIBUTION])
    require(spec == {"action": ACTION, "roots": ORIGINS, "audits": [AUDIT]},
            "Contribution does not retain exactly 20 implementation roots and Audit")
    require(len(REQUIRED_HEADS) == 91 and len(CONTRACT_BODIES) == 18
            and len({row["name"] for row in REQUIRED_HEADS}) == 91
            and {row["module"] for row in REQUIRED_HEADS} == set(ORIGINS)
            and Counter(row["kind"] for row in REQUIRED_HEADS) ==
                Counter({"theorem": 73, "definition": 18})
            and set(CONTRACT_BODIES) ==
                {row["name"] for row in REQUIRED_HEADS if row["kind"] == "definition"},
            "Frozen actual-public-type/body scope is inconsistent")
    def node(commit):
        rows = [row for row in js(frozen(args.repo, commit, "blueprint/milestones.json"))["nodes"]
                if row.get("id") == ACTION]
        require(len(rows) == 1, "Original action is absent or duplicated")
        return rows[0]
    original, current = node(ORIGINAL_BASE), node(source)
    require(original["needs"] == current["needs"] == NEEDS
            and all(current[key] == original[key] for key in ("id", "statement", "assumptions")),
            "Original statement, assumptions or five ordered prerequisites changed")
    return source, base, {
        "proof_head": PROOF_HEAD, "source_commit": source, "integration_base": base,
        "original_action_commit": ORIGINAL_BASE, "original_action": original,
        "compiled_action": current, "source_control_sha256": PINS,
        "required_public_heads": REQUIRED_HEADS, "expanded_definition_bodies": CONTRACT_BODIES,
        "source_binding_scope": "Exact 21 owned sources and reviewed controls; no complete transitive source rehash is inferred from the original plan.",
    }


def read_packet(args):
    with zipfile.ZipFile(args.artifact) as archive:
        entries = archive.infolist()
        require(len(entries) == 3 and {item.filename for item in entries} ==
                {"manifest.json", "evidence.tar.gz", "evidence.sha256"},
                "Unexpected or duplicate original ZIP inventory")
        for item in entries:
            safe_path(item.filename)
            require(not item.is_dir() and not (item.flag_bits & 1)
                    and stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG),
                    "Nonregular, linked or encrypted ZIP member")
        require(archive.getinfo("manifest.json").file_size <= 1024**2
                and archive.getinfo("evidence.sha256").file_size <= 256
                and archive.getinfo("evidence.tar.gz").file_size <= MAX_COMPRESSED
                and sum(item.file_size for item in entries) <= MAX_ZIP,
                "Expanded ZIP exceeds a declared bound")
        outer = archive.read("manifest.json")
        compressed = archive.read("evidence.tar.gz")
        sidecar = archive.read("evidence.sha256").decode("ascii")
    require(sidecar == sha(compressed) + "  evidence.tar.gz\n",
            "Original inner archive checksum differs")
    require(len(compressed) == BINDING["archive_bytes"]
            and sha(compressed) == BINDING["archive_sha256"],
            "Original inner archive or manifest differs from the enabled request")
    for path, raw in ((args.inner_archive, compressed),
                      (args.outer_manifest, outer), (args.sidecar, sidecar.encode("ascii"))):
        with path.open("xb") as output:
            output.write(raw)
    manifest = js(outer)
    require(isinstance(manifest["files"], dict) and len(manifest["files"]) <= 255,
            "Invalid or oversized declared tar inventory")
    contents, observed, total = {}, {}, 0
    with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as archive:
        for member in archive:
            safe_path(member.name)
            require(member.isfile() and not member.linkname and member.name not in observed
                    and 0 <= member.size <= MAX_PAYLOAD and len(observed) < 256,
                    "Duplicate, nonregular, linked or oversized tar member")
            total += member.size
            require(total <= MAX_PAYLOAD + 1024**2, "Expanded tar exceeds its bound")
            stream = archive.extractfile(member)
            require(stream is not None, "Missing regular tar member data")
            digest, size, chunks = hashlib.sha256(), 0, []
            with stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    size += len(block)
                    digest.update(block)
                    if not member.name.startswith("run/strict/"):
                        chunks.append(block)
            require(size == member.size, "Truncated tar member")
            observed[member.name] = {"bytes": size, "sha256": digest.hexdigest()}
            if chunks or size == 0:
                contents[member.name] = b"".join(chunks)
        tail = archive.fileobj.read(10241)
        require(len(tail) <= 10240 and not any(tail) and archive.fileobj.read(1) == b"",
                "Trailing hidden archive or payload")
    require(contents.pop("manifest.json", None) == outer, "Inner/outer manifests differ")
    observed.pop("manifest.json", None)
    require(observed == manifest["files"]
            and manifest["uncompressed_bytes"] == sum(row["bytes"] for row in observed.values())
            and manifest["uncompressed_bytes"] <= MAX_PAYLOAD,
            "Manifest does not bind the exact complete tar inventory")
    source_files = {"source/" + path for path in PINS}
    output_files = {"run/strict/" + module.replace(".", "/") + suffix
                    for module in ROOTS for suffix in COMPANIONS}
    run_files = {"run/" + name for name in
                 ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")}
    run_files |= {"run/logs/" + name for name in
                  ("incremental.log", "fresh-driver.log", *(module + ".log" for module in ROOTS))}
    require(type(manifest.get("donor_receipt_present")) is bool,
            "Missing actual donor-receipt presence flag")
    extra = {DONOR_RECEIPT} if manifest["donor_receipt_present"] else set()
    require(set(observed) == source_files | output_files | run_files | extra,
            "Missing or unexpected exact source, receipt, log or owned output member")
    return manifest, contents, observed, sha(compressed), sha(outer)



def verify_receipts(args, manifest, data, members, source, base):
    plan, summary, inherited, strict = (js(data["run/" + name]) for name in
        ("plan.json", "summary.json", "strict-inherited.json", "strict-results.json"))
    identity = manifest["identity"]
    source_hashes = {module: PINS[module_path(module)] for module in ROOTS}
    require(plan["schema"] == summary["schema"] == identity["schema"] == "jain-lean-checkpoint-v1"
            and plan["source_commit"] == source and plan["roots"] == ROOTS
            and plan["audits"] == [AUDIT] and plan["action"] == ACTION
            and plan["base"] == plan["comparison_base"] == base
            and plan["whole_project"] is False and plan["source_sha256"] == source_hashes,
            "Incorrect original plan identity, exact root scope or owned source hashes")
    changed = git(args.repo, "diff", "--no-renames", "--name-only", base, source, "--").decode().splitlines()
    require(plan["changed_paths"] == changed, "Plan does not describe the exact checked integration diff")
    require(summary["plan"] == plan and summary["identity"] == identity and summary["exit_code"] == 0
            and summary["status"] == manifest["build_status"] == "strict-roots-passed-review-required",
            "Actual compiler summary is unsuccessful or inconsistent")
    require(identity["platform"] == "Linux" and identity["architecture"] == "x86_64"
            and identity["compiler_sha256"] == COMPILER_SHA
            and "version 4.36.0" in identity["compiler_version"]
            and data["source/lean-toolchain"].decode().strip() == "leanprover/lean4:v4.36.0"
            and identity["configuration"] == {path: PINS[path] for path in CONFIGS}
            and sha(json.dumps(identity, sort_keys=True).encode())[:32] == ABI,
            "Actual compiler/toolchain/configuration/ABI identity differs")
    require(manifest["strict_results_present"] is True
            and manifest["borrowed_inventory_present"] is True
            and manifest["borrowed_dependency_files_included"] is False
            and inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only"
            and strict["audits"] == [AUDIT]
            and strict["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Missing, unstable or weakened original fresh/inherited evidence")
    # run_logged prints its parent command to provider stdout, outside this
    # child-output log. The reviewed source and workflow pins authenticate the
    # exact Lake command; the successful original summary binds its completion.
    # Preserve the complete incremental log without inventing a command record.
    data["run/logs/incremental.log"].decode()
    records = strict["records"]
    require(len(records) == 21 and {record["module"] for record in records} == set(ROOTS),
            "Twenty-one unique fresh owned-root receipts are required")
    require(all(type(summary[key]) in (int, float) and math.isfinite(summary[key])
                for key in ("started_unix", "finished_unix", "elapsed_seconds"))
            and summary["finished_unix"] >= summary["started_unix"]
            and summary["elapsed_seconds"] >= 0, "Invalid original build timestamps")
    driver = data["run/logs/fresh-driver.log"].decode()
    by_module, remote_repo, remote_run, compiler, owned_reuse = {}, None, None, None, []
    shared_imports = {}
    compact = []
    for record in records:
        module = record["module"]
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True
                and record["source_sha256"] == source_hashes[module]
                and record["compiler_sha256"] == COMPILER_SHA,
                "Unsuccessful, unstable or differently sourced fresh root: " + module)
        command, invoked = record["compiler_command"], record["command"]
        require(len(command) == len(invoked) == 9
                and all(isinstance(item, str) for item in command + invoked)
                and command[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"]
                and command[4] == "-o" and command[6] == "-i" and invoked[1:] == command[1:],
                "Fresh compiler command does not preserve exact Werror/jobs/memory/source flags")
        relative, stem = module_path(module), "strict/" + module.replace(".", "/")
        require(command[8].endswith("/" + relative) and command[5].endswith("/" + stem + ".olean"),
                "Fresh source or output path does not identify this exact module")
        rr = command[8][:-len(relative)].rstrip("/")
        rn = command[5][:-len(stem + ".olean")].rstrip("/")
        safe_path(rr, absolute=True)
        safe_path(rn, absolute=True)
        if remote_repo is None:
            remote_repo, remote_run, compiler = rr, rn, command[0]
        require((rr, rn, command[0]) == (remote_repo, remote_run, compiler)
                and re.fullmatch(re.escape(rr) + r"/\.lean-ci/runs/[0-9]+", rn)
                and command[7] == rn + "/" + stem + ".ilean"
                and invoked[0] == rr + "/.lean-ci/toolchains/" + ABI + "/bin/lean"
                and compiler.endswith("/leanprover--lean4---v4.36.0/bin/lean"),
                "Fresh roots do not share the exact real compiler/gate/private namespace")
        require(driver.count("+ " + " ".join(invoked) + "\n") == 1,
                "Fresh driver omits or duplicates the actual compiler invocation")
        log = data["run/logs/" + module + ".log"]
        text = log.decode()
        require(sha(log) == record["log_sha256"] and text in driver,
                "Complete compiler log differs from its receipt/driver binding")
        require(not re.search(r"(?m)(?:^|\s)(?:error|warning):", text),
                "Actual fresh compiler log contains a diagnostic: " + module)
        outputs = {stem + suffix: members["run/" + stem + suffix]["sha256"] for suffix in COMPANIONS}
        require(record["outputs_sha256"] == outputs
                and all(members["run/" + path]["bytes"] > 0 for path in outputs),
                "Actual owned output six-tuple differs from the original fresh receipt")
        imported = record["imports_sha256"]
        require(isinstance(imported, dict) and imported
                and all(hex_hash(digest) for digest in imported.values()),
                "Missing or malformed actual imported-file hashes")
        for path, digest in imported.items():
            safe_path(path, absolute=True)
            require(path not in shared_imports or shared_imports[path] == digest,
                    "Actual imported file changes between fresh roots")
            shared_imports[path] = digest
        direct = set(re.findall(
            r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
            data["source/" + relative].decode())) & set(ROOTS)
        seen_owned = set()
        for prior_module in ROOTS:
            fresh_stem = rn + "/strict/" + prior_module.replace(".", "/")
            used = {path: digest for path, digest in imported.items() if path.startswith(fresh_stem + ".")}
            if used:
                require(prior_module in by_module, "Owned root used before its successful fresh receipt")
                wanted = {rn + "/" + path: digest
                          for path, digest in by_module[prior_module]["outputs_sha256"].items()}
                require(used == wanted, "Owned import is not the exact preceding fresh six-tuple")
                seen_owned.add(prior_module)
                owned_reuse.append({"consumer": module, "import": prior_module, "companions": 6})
            require(not any(path.endswith("/" + prior_module.replace(".", "/") + suffix)
                            and path != fresh_stem + suffix
                            for path in imported for suffix in COMPANIONS),
                    "Cached or alternate-namespace owned import was substituted")
        require(direct <= seen_owned, "A direct owned import is missing from actual compiler inputs")
        require(all(type(record[key]) in (int, float) and math.isfinite(record[key])
                    for key in ("started_unix", "elapsed_seconds"))
                and summary["started_unix"] <= record["started_unix"] <= summary["finished_unix"]
                and record["elapsed_seconds"] >= 0
                and record["started_unix"] + record["elapsed_seconds"] <= summary["finished_unix"] + 0.01,
                "Fresh compiler timestamps are invalid or outside the original build")
        for prior_module in seen_owned:
            prior = by_module[prior_module]
            require(prior["started_unix"] + prior["elapsed_seconds"] <= record["started_unix"] + 0.01,
                    "Actual owned import predates its claimed fresh completion")
        if by_module:
            prior_record = next(reversed(by_module.values()))
            require(prior_record["started_unix"] + prior_record["elapsed_seconds"]
                    <= record["started_unix"] + 0.01, "Fresh checks are not serial")
        by_module[module] = record
        compact.append({key: record[key] for key in
            ("module", "status", "exit_code", "inputs_stable", "source_sha256", "compiler_sha256",
             "compiler_command", "log_sha256", "outputs_sha256", "started_unix", "elapsed_seconds")}
            | {"actual_import_hash_entries": len(imported)})
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and borrowed, "Missing original inherited-byte inventory")
    for path, entry in borrowed.items():
        safe_path(path, absolute=True)
        require(path.startswith(remote_run + "/strict/") and hex_hash(entry["sha256"]),
                "Malformed inherited destination/hash")
        relative = path.removeprefix(remote_run + "/strict/")
        require(entry["source"] == remote_repo + "/.lake/build/lib/lean/" + relative,
                "Inherited record does not bind the exact original cached source")
        require(not any(relative.startswith(module.replace(".", "/") + ".") for module in ROOTS),
                "An owned root was borrowed from cache")
    fresh_outputs = {remote_run + "/" + path: digest
                     for record in records for path, digest in record["outputs_sha256"].items()}
    project_inputs, external_inputs = 0, 0
    for record in records:
        for path, digest in record["imports_sha256"].items():
            if path.startswith(remote_run + "/strict/"):
                project_inputs += 1
                if path in fresh_outputs:
                    require(fresh_outputs[path] == digest, "Fresh owned import hash changed")
                else:
                    require(path in borrowed and borrowed[path]["sha256"] == digest,
                            "Actual project import is absent or different in the inherited inventory")
            else:
                require("/JainFirst/" not in path
                        and not any(path.endswith("/JainFirst" + suffix) for suffix in COMPANIONS),
                        "A project import escaped the checked private namespace")
                external_inputs += 1
    return {
        "fresh_roots": 21, "fresh_output_companions": 126,
        "compiler_sha256": COMPILER_SHA, "compiler_version": identity["compiler_version"],
        "abi_key": ABI, "owned_import_reuses": owned_reuse,
        "borrowed_inventory_entries": len(borrowed),
        "actual_project_import_hash_bindings": project_inputs,
        "actual_external_import_hash_bindings": external_inputs,
        "actual_import_hash_entries": project_inputs + external_inputs,
        "incremental_command": ["lake", "--no-ansi", "--wfail", "build"]
            + ["+" + module + ":olean" for module in ROOTS],
        "incremental_command_binding": "The exact pinned ci.py and workflow specify this command; the original successful summary binds its completed phase. Parent invocation text is outside incremental.log; that complete child-output log is preserved without this extra claim.",
        "source_hash_scope": "The original plan hashes exactly the twenty-one owned sources.",
        "dependency_check_scope": "The unchanged authenticated Lake phase traces/rebuilds dependencies; original stable imported-byte records are cross-bound, not an independent replay of absent dependency binaries.",
    }, compact



def verify_cache(args, manifest):
    run = js(args.baseline_run_json.read_bytes())
    artifact = js(args.baseline_artifact_json.read_bytes())
    require(run["id"] == DONOR_RUN and run["run_attempt"] == 1
            and run["head_sha"] == DONOR_HEAD and run["head_branch"] == "main"
            and run["event"] == "push" and run["status"] == "completed" and run["conclusion"] == "success"
            and run["path"].split("@", 1)[0] == ".github/workflows/lean-ci.yml"
            and run["repository"]["full_name"] == REPOSITORY
            and run["head_repository"]["full_name"] == REPOSITORY,
            "Wrong original full-checkpoint provider run")
    require(artifact["id"] == DONOR_ARTIFACT and artifact["name"] == "lean-checkpoint-1"
            and artifact["expired"] is False and artifact["size_in_bytes"] == DONOR_ZIP_BYTES
            and artifact["digest"] == "sha256:" + DONOR_ZIP_SHA
            and artifact["workflow_run"]["id"] == DONOR_RUN
            and artifact["workflow_run"]["head_sha"] == DONOR_HEAD,
            "Wrong original full-checkpoint provider artifact")
    require((manifest["pinned_donor_run"], manifest["pinned_donor_attempt"],
             manifest["pinned_donor_artifact"]) == (DONOR_RUN, 1, DONOR_ARTIFACT),
            "Producer changed its pinned donor identities")
    matched = manifest["incremental_cache_matched_key"]
    require(matched is None or isinstance(matched, str), "Malformed matched cache key")
    if matched:
        require(matched.startswith("lean-v1-" + ABI + "-energy-convergence-5b52-full-48169698680-1-")
                and not manifest["donor_receipt_present"], "Incompatible cache match or stale donor receipt")
    else:
        require(manifest["donor_receipt_present"], "Owned-cache miss lacks original authenticated donor receipt")
    return {
        "matched_actions_cache_key": matched,
        "donor_run": DONOR_RUN, "donor_attempt": 1, "donor_artifact": DONOR_ARTIFACT,
        "official_donor_run_sha256": sha(args.baseline_run_json.read_bytes()),
        "official_donor_artifact_sha256": sha(args.baseline_artifact_json.read_bytes()),
        "scope": "Original provider and recorded restore provenance only; absent multi-gigabyte dependency payload is not re-downloaded or recompiled by this checker.",
    }


def verify_donor_receipt(manifest, data, cache):
    if not manifest["donor_receipt_present"]:
        return
    receipt = js(data[DONOR_RECEIPT])
    expected_run = {"id": DONOR_RUN, "run_attempt": 1, "event": "push",
                    "status": "completed", "conclusion": "success", "head_sha": DONOR_HEAD,
                    "head_branch": "main", "path": ".github/workflows/lean-ci.yml"}
    expected_artifact = {"id": DONOR_ARTIFACT, "name": "lean-checkpoint-1", "expired": False,
                         "size_in_bytes": DONOR_ZIP_BYTES, "digest": "sha256:" + DONOR_ZIP_SHA}
    expected_producer = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(DONOR_RUN),
                         "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
                         "GITHUB_SHA": DONOR_HEAD, "GITHUB_WORKFLOW_SHA": DONOR_HEAD}
    require(receipt["schema"] == "energy-convergence-5b52-donor-receipt/v1"
            and receipt["run"] == expected_run and receipt["artifact"] == expected_artifact
            and receipt["checkpoint_sha256"] == DONOR_TAR_SHA
            and receipt["source_commit"] == DONOR_HEAD and receipt["producer"] == expected_producer
            and receipt["identity"] == manifest["identity"] and receipt["abi_key"] == ABI
            and receipt["donor_state"] == ".lean-ci/donor-48169698680"
            and receipt["cache"] == ".lean-ci/cache"
            and receipt["acceptance"] == "dependency-cache-only-fresh-owned-root-checks-required",
            "Authenticated donor restore receipt differs from the exact original compiler/provider")
    cache["original_restore_receipt_sha256"] = sha(data[DONOR_RECEIPT])
    cache["original_checkpoint_tar_sha256"] = DONOR_TAR_SHA




def verify_audit(data):
    categories = ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")
    rows = {kind: [] for kind in categories}
    marker = "CONTINUATION_ENERGY_CONVERGENCE_"
    for line in data["run/logs/" + AUDIT + ".log"].decode().splitlines():
        match = re.search(marker + r"(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\{.*\})\s*$", line)
        if match:
            rows[match[1]].append(js(match[2]))
        elif marker in line:
            raise ValueError("Malformed or truncated structured actual audit output")
    require(len(rows["PUBLIC"]) == 91 and len(rows["CONTRACT"]) == 18
            and len(rows["ORIGIN"]) == 20 and len(rows["TOTAL"]) == 1,
            "Incomplete actual public/body/origin/total audit output")
    heads = {row["name"]: {key: row[key] for key in ("module", "kind")}
             for row in REQUIRED_HEADS}
    bodies = set(CONTRACT_BODIES)
    public = {row["name"]: row for row in rows["PUBLIC"]}
    contracts = {row["name"]: row for row in rows["CONTRACT"]}
    declarations = {row["name"]: row for row in rows["AXIOMS"]}
    origins = {row["module"]: row for row in rows["ORIGIN"]}
    require(len(public) == len(rows["PUBLIC"]) and set(public) == set(heads)
            and len(contracts) == len(rows["CONTRACT"]) and set(contracts) == bodies
            and len(declarations) == len(rows["AXIOMS"])
            and len(origins) == len(rows["ORIGIN"]) and set(origins) == set(ORIGINS),
            "Duplicate, missing or different actual-origin/public/body inventory")
    kinds = {"axiom", "definition", "theorem", "opaque", "quotient",
             "inductive", "constructor", "recursor"}
    for name, row in declarations.items():
        require(isinstance(name, str) and name and row["module"] in ORIGINS
                and row["kind"] in kinds
                and all(type(row[key]) is bool for key in ("private", "exported", "required_public"))
                and row["required_public"] == (name in heads)
                and isinstance(row["axioms"], list)
                and len(row["axioms"]) == len(set(row["axioms"])) and set(row["axioms"]) <= AXIOMS
                and type(row["type_fingerprint"]) is int and row["type_fingerprint"] >= 0,
                "Invalid originating declaration or nonstandard recursive axiom: " + name)
    type_bindings, body_bindings = {}, {}
    for name, expected in heads.items():
        p, d = public[name], declarations.get(name)
        require(d is not None and all(p[key] == d[key] == expected[key] for key in ("module", "kind"))
                and d["private"] is False and d["exported"] is True
                and p["type_fingerprint"] == d["type_fingerprint"]
                and type(p["type_fingerprint"]) is int and p["type_fingerprint"] >= 0
                and isinstance(p["type"], str) and p["type"].strip() and "⋯" not in p["type"]
                and isinstance(p["level_parameters"], list)
                and all(isinstance(level, str) for level in p["level_parameters"])
                and len(p["level_parameters"]) == len(set(p["level_parameters"])),
                "Actual complete public type/kind/origin/export binding differs: " + name)
        type_bindings[name] = {"module": p["module"], "kind": p["kind"],
                               "type_sha256": sha(p["type"].encode()),
                               "type_fingerprint": p["type_fingerprint"]}
    for name in bodies:
        row = contracts[name]
        require(heads[name]["kind"] == "definition"
                and row["module"] == heads[name]["module"]
                and isinstance(row["body"], str) and row["body"].strip() and "⋯" not in row["body"]
                and type(row["body_fingerprint"]) is int and row["body_fingerprint"] >= 0,
                "Actual complete contract-definition body differs: " + name)
        body_bindings[name] = {"module": row["module"], "kind": "definition",
                               "body_sha256": sha(row["body"].encode()),
                               "body_fingerprint": row["body_fingerprint"]}
    def count(selected):
        required = [row for row in selected if row["required_public"]]
        census = Counter(row["kind"] for row in required)
        return {
            "declarations": len(selected), "private": sum(row["private"] for row in selected),
            "exported": sum(row["exported"] for row in selected),
            "required_public": len(required), "required_theorems": census["theorem"],
            "required_definitions": census["definition"], "required_inductives": census["inductive"],
            "distinct_axioms": sorted(set().union(*(set(row["axioms"]) for row in selected))),
        }
    def matches(reported, computed):
        return all(reported[key] == value for key, value in computed.items() if key != "distinct_axioms") \
            and len(reported["distinct_axioms"]) == len(computed["distinct_axioms"]) \
            and set(reported["distinct_axioms"]) == set(computed["distinct_axioms"])
    independent_origins = {}
    for owner, reported in origins.items():
        computed = count([row for row in declarations.values() if row["module"] == owner])
        require(computed["declarations"] > 0 and matches(reported, computed),
                "Actual origin census differs from private/generated declaration rows")
        independent_origins[owner] = computed
    totals, reported = count(list(declarations.values())), rows["TOTAL"][0]
    require(matches(reported, totals) and reported["modules"] == 20
            and totals["required_public"] == 91 and totals["required_theorems"] == 73
            and totals["required_definitions"] == 18 and totals["required_inductives"] == 0
            and len(reported["allowed_axioms"]) == 3 and set(reported["allowed_axioms"]) == AXIOMS,
            "Actual aggregate audit differs from the exact exhaustive 20-origin contract")
    return {
        "origins": independent_origins, "totals": totals, "public_types": type_bindings,
        "contract_bodies": body_bindings, "expanded_definition_bodies": 18,
        "expression_check": "The exact pinned Audit checks actual Lean types/bodies for metavariables, free variables, loose bound variables and incomplete printing; these records preserve its full pretty-printed expressions.",
    }, rows


def readable_files(args, data, source_info, receipt_info, compact, audit, rows):
    require(not args.readable.exists(), "Refusing to overwrite an existing readable evidence directory")
    args.readable.mkdir(parents=True)
    files, storage = {}, {}
    def save(name, raw):
        safe_path(name)
        require("/" not in name and len(raw) <= MAX_PAYLOAD, "Oversized or non-flat readable output")
        path = args.readable / name
        with path.open("xb") as stream:
            stream.write(raw)
        files[name] = {"bytes": len(raw), "sha256": sha(raw)}
    def compressed(name, member):
        raw = data[member]
        buffer = io.BytesIO()
        with gzip.GzipFile(filename="", mode="wb", fileobj=buffer, compresslevel=6, mtime=0) as stream:
            stream.write(raw)
        payload = buffer.getvalue()
        require(gzip.decompress(payload) == raw, "Complete gzip round-trip differs from the original member")
        save(name, payload)
        storage[name] = {
            "original_tar_member": member, "uncompressed_bytes": len(raw), "uncompressed_sha256": sha(raw),
            "compressed_bytes": len(payload), "compressed_sha256": sha(payload),
            "parameters": {"filename": "", "mtime": 0, "compresslevel": 6},
            "complete_roundtrip_verified": True,
        }
    save("audit-public-types.json", encoded(rows["PUBLIC"]))
    save("audit-contract-bodies.json", encoded(rows["CONTRACT"]))
    save("audit-origins.json", encoded({"origins": rows["ORIGIN"], "total": rows["TOTAL"][0],
                                      "independently_counted": audit["totals"]}))
    save("audit-declarations.jsonl", b"".join(
        (json.dumps(row, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
        for row in rows["AXIOMS"]))
    save("source-snapshot.json", encoded(source_info))
    save("receipt-summary.json", encoded({"compiler_evidence": receipt_info, "records": compact}))
    for name in ("plan.json", "summary.json", "strict-results.json"):
        save(name, data["run/" + name])
    compressed("audit.log.gz", "run/logs/" + AUDIT + ".log")
    compressed("strict-inherited.json.gz", "run/strict-inherited.json")
    compressed("incremental.log.gz", "run/logs/incremental.log")
    compressed("fresh-driver.log.gz", "run/logs/fresh-driver.log")
    if DONOR_RECEIPT in data:
        save("donor-receipt.json", data[DONOR_RECEIPT])
    require(len(files) == (14 if DONOR_RECEIPT in data else 13)
            and sum(row["bytes"] for row in files.values()) <= MAX_PAYLOAD,
            "Readable evidence inventory or aggregate budget differs")
    return files, storage



def publication_plan(selected):
    """Seal whole-file and ordered part hashes before the first remote POST."""
    files, total, parts = {}, 0, 0
    for name in sorted(selected):
        path = selected[name]
        plain_file(path)
        size = path.stat().st_size
        require(size <= MAX_TOTAL_BLOB_BYTES, "Selected file exceeds the total storage bound")
        total += size
        whole = hashlib.sha256()
        rows = []
        offset = 0
        with path.open("rb") as source:
            while True:
                raw = source.read(MAX_BLOB_BYTES)
                if not raw:
                    if not rows:
                        rows.append({"index": 0, "offset": 0, **record(b"")})
                    break
                whole.update(raw)
                rows.append({"index": len(rows), "offset": offset, **record(raw)})
                offset += len(raw)
        require(offset == size, "Selected file changed while sealing: " + name)
        files[name] = {"bytes": size, "sha256": whole.hexdigest(),
                       "encoding": "ordered-binary-parts", "parts": rows}
        parts += len(rows)
    require(total <= MAX_TOTAL_BLOB_BYTES and parts <= MAX_BLOB_PARTS,
            "Complete selected evidence exceeds its explicit storage budget")
    return files, total, parts


def publish(repo, directory, selected, files):
    published = {}
    progress = directory / "publication-progress.json"
    progress.write_bytes(encoded(published))
    for name in sorted(files):
        path = selected[name]
        row = files[name]
        require(path.stat().st_size == row["bytes"] and file_sha(path) == row["sha256"],
                "Selected file changed before publication: " + name)
        completed = []
        with path.open("rb") as source:
            for part in row["parts"]:
                raw = source.read(part["bytes"])
                require(record(raw) == {key: part[key] for key in ("bytes", "sha256", "git_blob_sha1")},
                        "Part changed before publication: " + name)
                body = json.dumps({"content": base64.b64encode(raw).decode("ascii"),
                                   "encoding": "base64"}).encode()
                response = js(subprocess.check_output(
                    ["gh", "api", "--method", "POST", f"repos/{REPOSITORY}/git/blobs", "--input", "-"],
                    cwd=repo, input=body,
                ))
                require(response.get("sha") == part["git_blob_sha1"],
                        "GitHub returned a different content-addressed blob identity")
                completed.append({**part, "returned_git_blob_sha1": response["sha"]})
                published[name] = {**row, "parts": completed}
                progress.write_bytes(encoded(published))
            require(not source.read(1), "Selected file grew while publishing: " + name)
    require(all(published[name]["parts"] == [
        {**part, "returned_git_blob_sha1": part["git_blob_sha1"]} for part in row["parts"]
    ] for name, row in files.items()), "Unreferenced blob publication is incomplete")
    return published




def main():
    global BINDING, PINS, PROOF_HEAD, RUN_ID, ATTEMPT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request-template", action="store_true")
    options = parser.parse_args()
    if options.request_template:
        print(encoded(request_template()).decode(), end="")
        return
    repo = Path.cwd().resolve()
    request = request_guard(repo)
    receiver_source, controls = consumer_guard(repo, request)
    BINDING = request
    PINS = dict(request["source_pins"])
    PROOF_HEAD, RUN_ID, ATTEMPT = request["proof_head"], request["run_id"], request["attempt"]
    directory = repo / DIRECTORY
    directory.mkdir(exist_ok=False)
    run = api(repo, directory,
              f"repos/{REPOSITORY}/actions/runs/{RUN_ID}/attempts/{ATTEMPT}", "official-run.json")
    expected_run = {"id": RUN_ID, "run_attempt": ATTEMPT, "head_sha": PROOF_HEAD,
                    "head_branch": BRANCH, "event": "pull_request", "path": WORKFLOW}
    require(all(run.get(key) == value for key, value in expected_run.items())
            and all(run.get(key, {}).get("full_name") == REPOSITORY
                    for key in ("repository", "head_repository"))
            and any(row.get("number") == 195 for row in run.get("pull_requests", [])),
            "Exact requested scoped producer identity differs")
    if run.get("status") != "completed" or run.get("conclusion") != "success":
        availability = {
            "schema": RECEIPT_SCHEMA, "status": "exact-producer-not-successful",
            "run_id": RUN_ID, "attempt": ATTEMPT,
            "producer_status": run.get("status"), "producer_conclusion": run.get("conclusion"),
            "evidence_verified": False, "mathematical_acceptance": False, "git_blobs_created": 0,
        }
        (directory / "availability.json").write_bytes(encoded(availability))
        raise ValueError("Exact producer has not succeeded; zero evidence blobs created")
    listing = api(repo, directory,
                  f"repos/{REPOSITORY}/actions/runs/{RUN_ID}/artifacts?per_page=100",
                  "official-artifacts.json")
    require(listing["total_count"] == len(listing["artifacts"]),
            "Provider artifact listing is incomplete")
    matches = [row for row in listing["artifacts"] if row.get("id") == request["artifact_id"]
               and row.get("name") == request["artifact_name"]]
    require(len(matches) == 1, "Exact artifact identity is absent or ambiguous")
    artifact = api(repo, directory,
                   f'repos/{REPOSITORY}/actions/artifacts/{request["artifact_id"]}',
                   "official-artifact.json")
    require(artifact == matches[0], "Provider artifact changed between listing and exact lookup")
    require(artifact.get("expired") is False
            and artifact.get("size_in_bytes") == request["zip_bytes"]
            and artifact.get("digest") == "sha256:" + request["zip_sha256"]
            and artifact.get("workflow_run", {}).get("id") == RUN_ID
            and artifact["workflow_run"].get("head_sha") == PROOF_HEAD,
            "Exact provider artifact failed the fixed request binding")
    api(repo, directory, f"repos/{REPOSITORY}/actions/runs/{DONOR_RUN}/attempts/1",
        "baseline-official-run.json")
    api(repo, directory, f"repos/{REPOSITORY}/actions/artifacts/{DONOR_ARTIFACT}",
        "baseline-official-artifact.json")
    archive = directory / "original-artifact.zip"
    capture(repo, ["gh", "api", "--method", "GET",
                  f'repos/{REPOSITORY}/actions/artifacts/{request["artifact_id"]}/zip'],
            archive, MAX_ZIP)
    args = SimpleNamespace(
        repo=repo, artifact=archive, run_json=directory / "official-run.json",
        artifact_json=directory / "official-artifact.json",
        baseline_run_json=directory / "baseline-official-run.json",
        baseline_artifact_json=directory / "baseline-official-artifact.json",
        inner_archive=directory / "evidence.tar.gz",
        outer_manifest=directory / "manifest.json", sidecar=directory / "evidence.sha256",
        readable=directory / "readable", output=directory / "evidence-review.json",
    )
    _, _, zip_digest = verify_provider(args)
    for commit in (request["checked_source"], PROOF_HEAD, ORIGINAL_BASE, PROOF_ANCHOR):
        ensure_object(repo, commit)
    manifest, data, members, tar_digest, manifest_digest = read_packet(args)
    source, base, source_info = source_binding(args, manifest, data)
    compiler, compact = verify_receipts(args, manifest, data, members, source, base)
    cache = verify_cache(args, manifest)
    verify_donor_receipt(manifest, data, cache)
    audit, rows = verify_audit(data)
    readable, storage = readable_files(args, data, source_info, compiler, compact, audit, rows)
    report = {
        "schema": SCHEMA, "status": STATUS, "mathematical_acceptance": False,
        "proof_head": PROOF_HEAD, "source_commit": source, "integration_base": base,
        "action": ACTION, "receiver_source_commit": receiver_source,
        "receiver_helper_sha256": controls[RECEIVER_HELPER]["sha256"],
        "official_run": {"id": RUN_ID, "attempt": ATTEMPT,
                         "metadata_sha256": file_sha(args.run_json)},
        "artifact": {"id": artifact["id"], "name": artifact["name"],
                     "zip_sha256": zip_digest, "zip_bytes": archive.stat().st_size,
                     "metadata_sha256": file_sha(args.artifact_json),
                     "inner_tar_sha256": tar_digest, "manifest_sha256": manifest_digest,
                     "inventory_files": len(members),
                     "uncompressed_bytes": manifest["uncompressed_bytes"]},
        "source_binding": source_info, "compiler_evidence": compiler,
        "cache_provenance": cache, "exhaustive_audit": audit,
        "readable_files": readable, "gzip_storage": storage,
        "limits": [
            "Verified original compiler bytes only; independent mathematical/original-contract acceptance remains required.",
            "Exact GitHub execution and pinned compiler/common gates remain trusted infrastructure.",
            "Absent borrowed dependency binaries are not independently rehashed or recompiled; original stable input bindings are cross-checked.",
            "No producer Python, transported executable or Lean compiler is executed by this receiver.",
        ],
    }
    with args.output.open("xb") as output:
        output.write(encoded(report))
    require(args.output.stat().st_size <= MAX_JSON_BYTES, "Verification report exceeds its bound")
    selected = {
        "original-artifact.zip": archive, "evidence.tar.gz": args.inner_archive,
        "evidence.sha256": args.sidecar, "manifest.json": args.outer_manifest,
        "evidence-review.json": args.output, "request.json": repo / REQUEST,
    }
    for name in ("official-run.json", "official-artifacts.json", "official-artifact.json",
                 "baseline-official-run.json", "baseline-official-artifact.json"):
        selected[name] = directory / name
    for name, row in readable.items():
        path = args.readable / name
        plain_file(path)
        require(path.stat().st_size == row["bytes"] and file_sha(path) == row["sha256"],
                "Readable evidence changed after verification")
        selected["readable/" + name] = path
    files, total, parts = publication_plan(selected)
    require(request_guard(repo) == request
            and consumer_guard(repo, request) == (receiver_source, controls),
            "Receiver controls changed before the first publication operation")
    producer = {key: os.environ.get(key) for key in (
        "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
        "GITHUB_WORKFLOW_SHA", "GITHUB_WORKFLOW_REF", "GITHUB_REF", "GITHUB_EVENT_NAME")}
    receipt = {
        "schema": RECEIPT_SCHEMA,
        "status": "evidence-verified-review-required-and-unreferenced-blobs-created",
        "mathematical_acceptance": False,
        "proof_head": PROOF_HEAD, "source_commit": source, "integration_base": base,
        "proof_run_id": RUN_ID, "proof_run_attempt": ATTEMPT, "artifact_id": artifact["id"],
        "receiver_source_commit": receiver_source, "receiver_producer": producer,
        "control_files": controls, "request": request,
        "verification_report": record(args.output.read_bytes()),
        "gzip_storage": storage, "total_blob_bytes": total, "blob_parts": parts, "files": files,
        "remote_operations": {"git_blobs_created": parts, "trees_created": 0,
                              "commits_created": 0, "refs_changed": 0,
                              "pull_requests_created": 0, "status_updates": 0},
        "limits": {"original_zip_bytes": MAX_ZIP, "per_blob_bytes": MAX_BLOB_BYTES,
                   "total_blob_bytes": MAX_TOTAL_BLOB_BYTES, "blob_parts": MAX_BLOB_PARTS},
        "scope": "Complete original compiler packet and structured audit verified and transported; independent original-contract review and root-owned durable Git attachment remain separate.",
    }
    require(len(encoded(receipt)) <= MAX_RECEIPT_BYTES, "Complete receipt exceeds its compact bound")
    (directory / "publication-inventory.json").write_bytes(encoded(files))
    receipt["files"] = publish(repo, directory, selected, files)
    final = encoded(receipt)
    require(len(final) <= MAX_RECEIPT_BYTES, "Final receipt exceeds its compact bound")
    (directory / "receipt.json").write_bytes(final)
    print("CONTINUATION_ENERGY_CONVERGENCE_BLOBS_5B52 " + json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError,
            zipfile.BadZipFile, tarfile.TarError, RecursionError, UnicodeError) as error:
        print(json.dumps({"schema": RECEIPT_SCHEMA, "status": "rejected",
                          "reason": str(error), "mathematical_acceptance": False}),
              file=sys.stderr)
        sys.exit(1)
