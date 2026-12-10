#!/usr/bin/env python3
"""Local mocked safety checks; never reconstruct, connect, or publish anything."""
from __future__ import annotations

import argparse
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def forbidden(*args, **kwargs):
    raise AssertionError("Real network/process invocation is forbidden in these local mocks")


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--actual-root", type=Path, required=True)
    parser.add_argument("--review", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    assert not args.out.exists()
    assert not args.out.resolve().is_relative_to(args.actual_root.resolve())
    source = args.source_dir / "reconstruct_reviewed_metadata_4f58.py"
    publisher = args.source_dir / "publish_reconstructed_metadata_4f58.py"
    source_bytes = source.read_bytes()
    publisher_bytes = publisher.read_bytes()
    review_bytes = args.review.read_bytes()
    review = json.loads(review_bytes)
    assert review["result"] == "accepted"
    assert digest(review_bytes) == "3ae2f67e8a02fd10e624bd86ff8629a07891e87c0da0ca46498b00246d5c80a2"
    controller = load_module("independent_reconstruction_606", source)
    wrapper = load_module("independent_publication_606", publisher)
    controller.require_final_pins()
    wrapper.require_final_pins()
    assert wrapper.RECONSTRUCTION_SOURCE_SHA256 == digest(source_bytes)
    assert wrapper.RECONSTRUCTION_SOURCE_BYTES == len(source_bytes)
    assert wrapper.FILES == review["reviewedFiles"]
    assert tuple(item["path"] for item in wrapper.FILES) == controller.PATHS
    assert controller.REVIEW_SHA == wrapper.OUTPUT_REVIEW_SHA256 == digest(review_bytes)
    assert controller.ANCHOR == wrapper.MANIFEST_COMMIT
    assert controller.MANIFEST_SHA == wrapper.MANIFEST_SHA256
    assert controller.BINDINGS_SHA == wrapper.BINDINGS_SHA256 == review["acceptedBindingsSha256"]
    assert controller.TIMESTAMP == wrapper.ACCEPTED_TIMESTAMP == review["generatedTimestamp"]
    assert controller.BASE == wrapper.PUBLICATION_BASE == review["publicationBaseCommit"]
    assert controller.EVIDENCE == wrapper.EVIDENCE_COMMIT == review["acceptedEvidenceCommit"]
    assert controller.PROOF == wrapper.PROOF_COMMIT == review["proofSourceCommit"]

    actual = {}
    for spec in review["reviewedFiles"]:
        raw = (args.actual_root / spec["path"]).read_bytes()
        wrapper.verify_text(raw, spec)
        actual[spec["path"]] = raw

    socket.socket = forbidden
    socket.create_connection = forbidden
    subprocess.run = forbidden
    subprocess.Popen = forbidden
    subprocess.check_output = forbidden
    urllib.request.urlopen = forbidden
    checks = []

    html = actual["blueprint/index.html"]
    accepted_token = ('"generated": "' + controller.TIMESTAMP + '"').encode()
    simulated_timestamp = "2030-01-02T03:04:05.123456+00:00"
    simulated_token = ('"generated": "' + simulated_timestamp + '"').encode()
    assert html.count(accepted_token) == 1
    simulated_normal_render = html.replace(accepted_token, simulated_token, 1)
    fixed, before_timestamp = controller.restore_timestamp(
        simulated_normal_render, review["renderedSourceDigest"])
    assert fixed == html and before_timestamp == simulated_timestamp
    try:
        controller.restore_timestamp(simulated_normal_render, "0" * 64)
        raise AssertionError("Wrong source digest was accepted")
    except ValueError:
        pass
    checks.append({"name": "only-recorded-payload-time-restored", "result": "passed",
                   "fullHtmlReturnsToActualReviewedBytes": True, "wrongSourceDigestRejected": True})

    assert wrapper.NoRedirect().redirect_request(None, None, 302, None, None,
                                                 "https://example.invalid/") is None
    checks.append({"name": "authenticated-redirect-disabled", "result": "passed"})

    synthetic_receipt = {
        "schema": "continuation-local-fullness-exact-metadata-reconstruction/v1",
        "result": "exact-reviewed-bytes-reconstructed",
        "publicationBaseCommit": wrapper.PUBLICATION_BASE,
        "acceptedEvidenceCommit": wrapper.EVIDENCE_COMMIT,
        "proofSourceCommit": wrapper.PROOF_COMMIT,
        "acceptedBindingsSha256": wrapper.BINDINGS_SHA256,
        "generatedDiffReviewSha256": wrapper.OUTPUT_REVIEW_SHA256,
        "originalManifestCommit": wrapper.MANIFEST_COMMIT,
        "originalManifestPath": wrapper.MANIFEST_PATH,
        "originalManifestSha256": wrapper.MANIFEST_SHA256,
        "acceptedGeneratedTimestamp": wrapper.ACCEPTED_TIMESTAMP,
        "noLeanRun": True, "byteReconstructionOnly": True,
        "outputs": copy.deepcopy(wrapper.FILES),
    }
    # This receipt exists only in mock memory; it is never saved or represented
    # as a real reconstruction run. Actual immutable reviewed outputs supply bytes.
    original_env = os.environ
    original_argv = sys.argv[:]
    original_read = wrapper.read_regular
    original_checkpoint = wrapper.checkpoint_receipt
    original_opener = urllib.request.build_opener
    cases = [("all-eight-before-token-and-post", None),
             ("tampered-eighth-file-before-token", "last-file"),
             ("wrong-evidence-binding-before-token", "binding"),
             ("uncertain-third-post-stops-without-retry", "uncertain-post"),
             ("wrong-third-returned-id-stops-without-retry", "wrong-response")]
    try:
        with tempfile.TemporaryDirectory(prefix="independent-606-safe-mocks-") as temporary:
            root = Path(temporary)
            pinned_source = root / wrapper.RECONSTRUCTION_SOURCE_NAME
            pinned_source.write_bytes(source_bytes)
            for name, fault in cases:
                events = []
                checkpoints = []
                post_count = [0]

                class TrackingEnvironment(dict):
                    def get(self, key, default=None):
                        if key == "GITHUB_TOKEN":
                            assert [event[1] for event in events if event[0] == "file"] == list(actual)
                            events.append(("token", None))
                        return super().get(key, default)

                os.environ = TrackingEnvironment({
                    "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": wrapper.REPOSITORY,
                    "GITHUB_REF": wrapper.BRANCH_REF, "GITHUB_EVENT_NAME": "push",
                    "GITHUB_SHA": "a" * 40, "RUNNER_TEMP": str(root),
                    "GITHUB_TOKEN": "mock-token-with-no-real-permissions",
                })

                def read_mock(_root, relative, maximum):
                    if relative == "reconstruction-receipt.json":
                        value = copy.deepcopy(synthetic_receipt)
                        if fault == "binding":
                            value["acceptedBindingsSha256"] = "0" * 64
                        return json.dumps(value).encode()
                    events.append(("file", relative))
                    raw = actual[relative]
                    assert len(raw) == maximum
                    if fault == "last-file" and relative == list(actual)[-1]:
                        raw = bytes([raw[0] ^ 1]) + raw[1:]
                    return raw

                def checkpoint_mock(_destination, value):
                    checkpoints.append(copy.deepcopy(value))

                class Response:
                    status = 201
                    def __init__(self, raw): self.raw = raw
                    def __enter__(self): return self
                    def __exit__(self, *args): return False
                    def read(self, maximum):
                        assert maximum == 65537
                        return self.raw

                class Opener:
                    def open(self, request, timeout):
                        post_count[0] += 1
                        index = post_count[0] - 1
                        spec = wrapper.FILES[index]
                        assert request.get_method() == "POST"
                        assert request.full_url == "https://api.github.com/repos/gexahedron/unit-vector-flows-lean/git/blobs"
                        assert request.get_header("Authorization") == "Bearer mock-token-with-no-real-permissions"
                        assert timeout == 90
                        payload = json.loads(request.data)
                        assert set(payload) == {"content", "encoding"} and payload["encoding"] == "utf-8"
                        assert payload["content"].encode() == actual[spec["path"]]
                        assert [event[0] for event in events].count("token") == 1
                        events.append(("post", spec["path"]))
                        if index == 2 and fault == "uncertain-post":
                            raise urllib.error.URLError("Deliberate local mocked uncertain response")
                        returned = "0" * 40 if index == 2 and fault == "wrong-response" else spec["gitBlobSha1"]
                        return Response(json.dumps({"sha": returned}).encode())

                def opener_mock(*handlers):
                    assert len(handlers) == 1 and isinstance(handlers[0], wrapper.NoRedirect)
                    return Opener()

                wrapper.read_regular = read_mock
                wrapper.checkpoint_receipt = checkpoint_mock
                urllib.request.build_opener = opener_mock
                sys.argv = [str(publisher), "publish", "--output-root",
                            str(root / wrapper.OUTPUT_DIRECTORY_NAME), "--reconstruction-source",
                            str(pinned_source), "--receipt",
                            str(root / wrapper.RECEIPT_DIRECTORY_NAME / "transport-receipt.json")]
                result = wrapper.main()
                tokens = sum(event[0] == "token" for event in events)
                confirmed = len(checkpoints[-1]["uploaded"])
                if fault is None:
                    assert (result, tokens, post_count[0], confirmed) == (0, 1, 8, 8)
                elif fault in {"last-file", "binding"}:
                    assert (result, tokens, post_count[0], confirmed) == (1, 0, 0, 0)
                else:
                    assert (result, tokens, post_count[0], confirmed) == (1, 1, 3, 2)
                checks.append({"name": name, "result": "passed", "exitCode": result,
                               "mockTokenReads": tokens, "mockPostCalls": post_count[0],
                               "mockConfirmedResponses": confirmed})
    finally:
        os.environ = original_env
        sys.argv = original_argv
        wrapper.read_regular = original_read
        wrapper.checkpoint_receipt = original_checkpoint
        urllib.request.build_opener = original_opener

    class FailedDiskParent:
        def mkdir(self, **kwargs):
            raise OSError("Deliberate local mocked disk-full failure")
    class FailedDiskDestination:
        parent = FailedDiskParent()
    buffer = io.StringIO()
    try:
        with contextlib.redirect_stdout(buffer):
            wrapper.checkpoint_receipt(FailedDiskDestination(), {"scope": "local mock only"})
        raise AssertionError("Mock disk failure was not reached")
    except OSError:
        pass
    assert buffer.getvalue().startswith("CONTINUATION_RECONSTRUCTION_RECEIPT_V1 ")
    assert json.loads(buffer.getvalue().split(" ", 1)[1]) == {"scope": "local mock only"}
    checks.append({"name": "receipt-printed-before-disk-failure", "result": "passed"})

    report = {"schema": "continuation-independent-local-publication-safety-checks/v1",
              "result": "accepted-mocked-safety-checks-only",
              "reconstructionSourceSha256": digest(source_bytes),
              "publisherSourceSha256": digest(publisher_bytes),
              "generatedDiffReviewSha256": digest(review_bytes),
              "checkScriptSha256": digest(Path(__file__).read_bytes()),
              "checks": checks, "realNetworkCalls": 0, "realTokensUsed": 0,
              "actualReconstructionExecuted": False, "actualPublicationExecuted": False,
              "actualReviewedFileBytesUnmodified": True,
              "boundary": "Synthetic receipt and API responses are confined to local mocks; no new hosted run or proof acceptance is claimed."}
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"result": report["result"], "checks": len(checks),
                      "receiptSha256": digest(args.out.read_bytes())}))


if __name__ == "__main__":
    main()
