#!/usr/bin/env python3
"""Preserve exact later hosted evidence on one new branch; never execute Lean."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile

import transport

require = transport.require
PREFIX = "docs/validation/relative-moving-sections-0d075/"
TRANSPORT_SHA256 = "f41f0556113c2fa4f0d85437815dca410ebb0cea060c8f09bb81ec1e35ff3440"
VALIDATOR_SHA256 = "c1b8641816b0fbe6e82bb58251dda3ef99c1f643bf8458abb2960f712d738aef"
CONFIGS = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py",
           "ci/lean/contributions/relative-moving-sections-0d075.json"}
RUNS = {
    48448349669: ("cdce14e4c799e9612f29cf095e6f989f68a40e2d",
                 "792b9b421088bd6421dfb8f967915517cd6a71d9", 148817814621),
    48449911444: ("1bf100c30373194350a9e15c2f7fa6ab30b86b23",
                 "3702aa3981146e63e1ed7293a756fb508860a7de", 148823173368),
}
PARTS = transport.SUFFIXES
ROOTS = set(transport.ROOTS)
AUDIT = transport.AUDIT
ASSEMBLER = "3c3ed7b48dee2045619a30b2ffff1ee0e0aed3db"

def checked_json(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON object key")
            result[key] = value
        return result
    return json.loads(path.read_bytes(), object_pairs_hook=unique)

def part_id(path):
    require(isinstance(path, str), "Artifact path is not text")
    if "/common-strict-run/strict/" in path:
        relative = path.split("/common-strict-run/strict/", 1)[1]
    elif "/lib/lean/" in path:
        relative = path.split("/lib/lean/", 1)[1]
    else:
        raise transport.Rejected("Artifact path has no recognized namespace")
    transport.safe_name(relative)
    for suffix in PARTS:
        if relative.endswith(suffix):
            module = relative[:-len(suffix)].replace("/", ".")
            require(module and all(c.isalnum() or c in "._'" for c in module),
                    "Artifact module name is invalid")
            return module, suffix
    raise transport.Rejected("Artifact has an unsupported companion suffix")

def input_id(path):
    require(isinstance(path, str), "Input path is not text")
    if "/.lake/packages/" in path and path.endswith(".lean"):
        return "package-source:" + path.split("/.lake/packages/", 1)[1]
    if "/src/lean/" in path:
        return "core-source:" + path.split("/src/lean/", 1)[1]
    if "/lib/lean/" in path:
        module, suffix = part_id(path)
        return "artifact:" + module + suffix
    if "/JainFirst/" in path and path.endswith(".lean"):
        return "project-source:JainFirst/" + path.split("/JainFirst/", 1)[1]
    if Path(path).name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        return "configuration:" + Path(path).name
    raise transport.Rejected("Original inherited receipt has an unknown input path")

def spec_check(spec):
    require(set(spec) == {"schema", "repository", "base_commit", "base_tree", "runs", "init_parts"},
            "Run specification field inventory differs")
    require(spec["schema"] == "jain-0d075-round9-compact-evidence-spec/v1" and
            spec["repository"] == transport.REPO, "Run specification identity differs")
    for key in ("base_commit", "base_tree"):
        require(transport.HEX40.fullmatch(spec[key]) is not None, "Explicit base identity absent")
    require(len(spec["runs"]) == 2, "Both explicitly pinned diagnostic runs are required")
    require(len({x["run"] for x in spec["runs"]}) == len(spec["runs"]), "Duplicate run")
    for pin in spec["runs"]:
        require(set(pin) == {"run", "job", "attempt", "artifact", "bytes", "zip_sha256",
                            "proof", "helper", "job_log_blob", "tar_sha256"}, "Run pin field inventory differs")
        require(pin["run"] in RUNS and
                (pin["proof"], pin["helper"], pin["job"]) == RUNS[pin["run"]],
                "Run source/helper/job pin differs")
        require(pin["attempt"] == 1 and isinstance(pin["artifact"], int) and pin["artifact"] > 0 and
                isinstance(pin["bytes"], int) and 0 < pin["bytes"] <= 64 * 1024 * 1024,
                "Provider identifier or archive size differs")
        require(transport.HEX64.fullmatch(pin["zip_sha256"]) and
                transport.HEX64.fullmatch(pin["tar_sha256"]) and
                transport.HEX40.fullmatch(pin["job_log_blob"]), "Invalid provider/log identity")
    require(set(spec["init_parts"]) == {"Init" + suffix for suffix in PARTS} and
            all(transport.HEX64.fullmatch(x) for x in spec["init_parts"].values()),
            "Exact six-part standard Init family is required")

def inherited_records(archive, req, qual):
    members = archive["members"]
    selected = req["selected_modules"]
    require(len(selected) == 2456 and len(req["expected_artifacts"]) == 3509 and
            len(req["external_boundaries"]) == 1053 and
            not any(req[x] for x in ("errors", "conflicts", "blockers")),
            "Inherited requirement inventory differs")
    require(set(req["owned_origins"]) == ROOTS - {AUDIT},
            "Inherited requirements contain a different owned implementation inventory")
    expected = {(m, s): h for m, row in req["expected_artifacts"].items() for s, h in row.items()}
    require(len(expected) == 21054 and all(set(row) == set(PARTS)
            for row in req["expected_artifacts"].values()), "Inherited family inventory differs")
    physical = {}
    for path, checksum in qual["physical_artifacts"].items():
        identity = part_id(path)
        require(identity not in physical and expected.get(identity) == checksum,
                "Qualified physical artifact differs")
        physical[identity] = checksum
    require(physical == expected, "Qualified physical inventory differs")
    source_map = {m.replace(".", "/") + ".lean": row["source_sha256"]
                  for m, row in selected.items()}
    require(qual["project_sources"] == source_map, "Qualified inherited source inventory differs")
    qualified_inputs = {}
    for path, checksum in qual["original_inputs"].items():
        identity = input_id(path)
        require(identity not in qualified_inputs or qualified_inputs[identity] == checksum,
                "Qualified input aliases conflict")
        qualified_inputs[identity] = checksum
    require(len(qual["original_inputs"]) == 24524, "Qualified input count differs")
    wanted = {}
    inherited_names = set()
    for module, row in selected.items():
        require(row["origin"] in ("PR77", "PR97"), "Unexpected original producer origin")
        receipt = "inherited/" + row["origin"] + "/receipts/" + module + ".json"
        log = "inherited/" + row["origin"] + "/logs/" + module + ".log"
        require(receipt in members and members[receipt]["sha256"] == row["receipt_sha256"],
                "Original inherited receipt identity differs")
        wanted[receipt] = (module, log)
        inherited_names.update((receipt, log))
    require({x for x in members if x.startswith("inherited/")} == inherited_names,
            "Inherited original receipt/log inventory differs")
    seen, recorded_inputs = set(), {}
    with tarfile.open(archive["raw_tar_path"], mode="r:") as tar:
        for member in tar:
            if not member.isfile() or not member.name.startswith("evidence/"):
                continue
            name = member.name.removeprefix("evidence/")
            if name not in wanted:
                continue
            module, log = wanted[name]
            with tar.extractfile(member) as stream:
                receipt_bytes = stream.read(transport.MAX_MEMBER + 1)
            require(transport.sha256(receipt_bytes) == members[name]["sha256"],
                    "Original receipt changed between archive passes")
            row = json.loads(receipt_bytes)
            require(row["exit_code"] == 0 and row["stable"] is True and
                    row["all_six_artifacts"] is True and
                    row["source_and_imports_before"] == row["source_and_imports_after"] and
                    row["compilerDistribution"]["lean_binary_sha256"] == transport.COMPILER,
                    "Original inherited receipt is not successful and stable")
            require(log in members and members[log]["sha256"] == row["log_sha256"],
                    "Original inherited compiler log differs")
            outputs, output_roots = {}, set()
            stem = "/" + module.replace(".", "/")
            for path, checksum in row["artifacts"].items():
                matched = [suffix for suffix in PARTS if path.endswith(stem + suffix)]
                require(len(matched) == 1, "Original output does not name its exact module")
                suffix = matched[0]
                require(suffix not in outputs, "Duplicate original output identity")
                outputs[suffix] = checksum
                output_roots.add(path[:-len(stem + suffix)])
            require(len(output_roots) == 1 and outputs ==
                    {suffix: expected[(module, suffix)] for suffix in PARTS},
                    "Original inherited six-part output record differs")
            for path, checksum in row["source_and_imports_before"].items():
                identity = input_id(path)
                require(qualified_inputs.get(identity) == checksum,
                        "Original receipt input differs from qualified cohort")
                require(identity not in recorded_inputs or recorded_inputs[identity] == checksum,
                        "Original inherited inputs conflict")
                recorded_inputs[identity] = checksum
            seen.add(name)
    require(seen == set(wanted) and recorded_inputs == qualified_inputs,
            "Original receipt coverage differs from qualified input inventory")
    return expected

def verify_run(api, pin, archive, init_parts):
    selected, members = archive["selected"], archive["members"]
    def parsed(name):
        require(name in selected, "Required original evidence member absent")
        return checked_json(selected[name])
    context = parsed("context.json")
    require(context["proof_source_commit"] == pin["proof"] and
            context["producer"]["GITHUB_SHA"] == pin["helper"] and
            str(context["producer"]["GITHUB_RUN_ID"]) == str(pin["run"]) and
            str(context["producer"]["GITHUB_RUN_ATTEMPT"]) == str(pin["attempt"]) and
            context["producer"]["GITHUB_REPOSITORY"] == transport.REPO,
            "Original run context differs")
    require(context["compiler_sha256"] == transport.COMPILER and
            context["requirements_sha256"] == transport.REQUIREMENTS,
            "Original compiler or requirement context differs")
    require(members["exact-inherited-cohort-requirements.json"]["sha256"] == transport.REQUIREMENTS and
            members["inherited-qualification.json"]["sha256"] == transport.QUALIFICATION,
            "The unchanged inherited qualification bytes differ")
    req, qual = parsed("exact-inherited-cohort-requirements.json"), parsed("inherited-qualification.json")
    expected = inherited_records(archive, req, qual)
    source_bindings = {}
    for name, path in selected.items():
        if name.startswith("proof-source/"):
            relative = name.removeprefix("proof-source/")
            original = api.source(pin["proof"], relative)
            require(original == path.read_bytes(), "Frozen source differs from exact proof commit")
            source_bindings[relative] = transport.sha256(original)
    expected_source_names = {m.replace(".", "/") + ".lean" for m in ROOTS} | CONFIGS
    require(set(source_bindings) == expected_source_names and
            source_bindings["tools/lean/ci.py"] == transport.COMMON,
            "Exact twelve frozen sources and five configurations differ")
    validator = api.source(pin["helper"], "tools/lean/moving-sections-0d075/validate.py")
    require(transport.sha256(validator) == VALIDATOR_SHA256 and
            selected["executed-validator.py"].read_bytes() == validator,
            "Executed validator differs from unchanged reviewed helper")
    contribution = parsed("proof-source/ci/lean/contributions/relative-moving-sections-0d075.json")
    require(contribution["action"] == "continuation-analysis--parameter-sections" and
            set(contribution["roots"]) == ROOTS - {AUDIT} and len(contribution["roots"]) == 11 and
            contribution["audits"] == [AUDIT], "Contribution root/action scope differs")
    plan = parsed("common-strict-run/plan.json")
    require(plan["source_commit"] == pin["proof"] and plan["whole_project"] is False and
            plan["action"] == contribution["action"] and len(plan["roots"]) == 12 and
            set(plan["roots"]) == ROOTS and plan["audits"] == [AUDIT] and
            plan["source_sha256"] == {m: source_bindings[m.replace(".", "/") + ".lean"] for m in ROOTS},
            "Original strict plan differs from source/root inventory")
    summary = parsed("strict-summary.json")
    require(summary["source_commit"] == pin["proof"] and
            summary["common_helper_sha256"] == transport.COMMON,
            "Original strict summary source binding differs")
    results = parsed("common-strict-run/strict-results.json")
    rows = results["records"]
    require(len(rows) == 12 and {x["module"] for x in rows} == ROOTS and
            results["audits"] == [AUDIT], "Original strict result inventory differs")
    borrowed = parsed("common-strict-run/strict-inherited.json")
    require(borrowed["inputs_stable"] is True and set(borrowed["owned_roots"]) == ROOTS and
            len(borrowed["owned_roots"]) == 12, "Borrowed namespace stability differs")
    configs = [p for p in qual["original_inputs"] if p.endswith("/lean-toolchain")]
    require(len(configs) == 1, "Qualified repository root is ambiguous")
    repo_prefix = configs[0].removesuffix("lean-toolchain")
    strict_prefix = repo_prefix + ".lean-ci/moving-0d075/evidence/common-strict-run/strict/"
    expected_borrowed = {
        strict_prefix + m.replace(".", "/") + suffix:
            {"source": repo_prefix + ".lake/build/lib/lean/" + m.replace(".", "/") + suffix,
             "sha256": expected[(m, suffix)]}
        for m in req["selected_modules"] for suffix in PARTS}
    require(len(expected_borrowed) == 14736 and borrowed["borrowed"] == expected_borrowed,
            "Borrowed project namespace has changed, missing, or owned artifacts")
    verified, outputs, available = [], {}, {}
    log_names, core_paths, imported_count = set(), {}, 0
    for row in rows:
        module, status = row["module"], row["status"]
        require(status in ("passed", "failed", "blocked-by-failed-owned-import"),
                "Unknown original strict status")
        observed = {"module": module, "status": status}
        if status == "blocked-by-failed-owned-import":
            require(set(row) == {"module", "status"}, "Blocked record includes an invocation")
            verified.append(observed)
            continue
        require(row["source_sha256"] == plan["source_sha256"][module] and
                row["compiler_sha256"] == transport.COMPILER and row["inputs_stable"] is True,
                "Reached root identity or input stability differs")
        command = row["compiler_command"]
        require(row["command"] == command and len(command) == 9 and
                command[0].endswith("/bin/lean") and command[1:5] ==
                ["-DwarningAsError=true", "-j1", "-M6000", "-o"] and
                command[5] == strict_prefix + module.replace(".", "/") + ".olean" and
                command[6:8] == ["-i", strict_prefix + module.replace(".", "/") + ".ilean"] and
                command[8] == repo_prefix + module.replace(".", "/") + ".lean",
                "Original strict command differs from unchanged compiler recipe")
        require(status == ("passed" if row["exit_code"] == 0 else "failed"),
                "Strict status disagrees with original exit code")
        for path, checksum in row["imports_sha256"].items():
            identity = part_id(path)
            imported_count += 1
            if identity[0] in ROOTS:
                require(path == strict_prefix + identity[0].replace(".", "/") + identity[1] and
                        available.get(identity) == checksum,
                        "Owned import was not an earlier successful fresh output")
            elif path in expected_borrowed:
                require(expected_borrowed[path]["sha256"] == checksum,
                        "Inherited project import differs from qualified namespace")
            elif path in qual["physical_artifacts"]:
                require(expected.get(identity) == checksum and
                        qual["physical_artifacts"][path] == checksum,
                        "External import differs from qualified original artifact")
            else:
                require(identity[0] == "Init" and init_parts.get("Init" + identity[1]) == checksum and
                        path == command[0].removesuffix("/bin/lean") + "/lib/lean/Init" + identity[1],
                        "Unqualified compiler import")
                require(path not in core_paths or core_paths[path] == checksum,
                        "Core import bytes differ between roots")
                core_paths[path] = checksum
        log = "common-strict-run/logs/" + module + ".log"
        require(log in members and members[log]["sha256"] == row["log_sha256"],
                "Original compiler log digest differs")
        log_names.add(log)
        observed.update(exit_code=row["exit_code"], inputs_stable=row["inputs_stable"],
                        log_sha256=row["log_sha256"], elapsed_seconds=row["elapsed_seconds"],
                        imported_parts=len(row["imports_sha256"]))
        family = {"strict/" + module.replace(".", "/") + suffix for suffix in PARTS}
        require(set(row["outputs_sha256"]) <= family, "Unexpected owned compiler output")
        for path, checksum in row["outputs_sha256"].items():
            name = "common-strict-run/" + path
            require(name in members and members[name]["sha256"] == checksum,
                    "Original owned output bytes differ from receipt")
            outputs[name] = checksum
        if status == "passed":
            require(set(row["outputs_sha256"]) == family, "Successful root lacks all six parts")
            for suffix in PARTS:
                available[(module, suffix)] = row["outputs_sha256"][
                    "strict/" + module.replace(".", "/") + suffix]
        observed["verified_output_parts"] = len(row["outputs_sha256"])
        verified.append(observed)
    require({x for x in members if x.startswith("common-strict-run/strict/")} == set(outputs) and
            {x for x in members if x.startswith("common-strict-run/logs/")} == log_names,
            "Unrecorded original owned output or compiler log")
    require(len(core_paths) == 6, "Exact implicit standard Init family not observed")
    all_passed = all(x["status"] == "passed" for x in rows)
    require(summary["status"] == ("passed" if all_passed else "failed") and
            summary["exit_code"] == (0 if all_passed else 1),
            "Original aggregate result disagrees with root records")
    return {"schema": "jain-0d075-current-run-record-reconciliation/v1",
            "status": "provider-source-original-records-and-digests-reconciled",
            "run_id": pin["run"], "artifact_id": pin["artifact"],
            "source_commit": pin["proof"], "helper_commit": pin["helper"],
            "provider_zip_sha256": pin["zip_sha256"], "provider_zip_bytes": pin["bytes"],
            "inner_tar_sha256": archive["inner_tar_sha256"],
            "raw_tar_sha256": archive["raw_tar_sha256"],
            "regular_members_rehashed": archive["regular_members"],
            "source_bindings": source_bindings, "executed_validator_sha256": VALIDATOR_SHA256,
            "qualified_project_modules": 2456, "qualified_parts": 21054,
            "original_inherited_receipts_and_logs": 2456, "original_inputs": 24524,
            "borrowed_project_parts": 14736, "core_imports_sha256": core_paths,
            "reached_import_parts": imported_count, "verified_output_parts": len(outputs),
            "result_counts": dict(Counter(x["status"] for x in rows)), "records": verified,
            "audit_compiler_status": next(x["status"] for x in rows if x["module"] == AUDIT),
            "acceptance": "Exact transport and original-record reconciliation only. "
                          "Independent actual-origin declaration and axiom-audit gates remain separate."}

def verify_compact_run(api, pin, archive, init_parts):
 selected,members=archive['selected'],archive['members']
 def parsed(n):
  require(n in selected,'Missing selected evidence')
  return checked_json(selected[n])
 context=parsed('context.json')
 require(context['proof_source_commit']==pin['proof'] and
  context['producer']['GITHUB_SHA']==pin['helper'] and
  context['producer']['GITHUB_RUN_ID']==str(pin['run']) and
  context['producer']['GITHUB_RUN_ATTEMPT']=='1' and
  context['producer']['GITHUB_REPOSITORY']==transport.REPO,'Wrong producer context')
 require(context['compiler_sha256']==transport.COMPILER and
  context['requirements_sha256']==transport.REQUIREMENTS and
  context['audit_executed'] is False,'Wrong diagnostic identity')
 require(members['exact-inherited-cohort-requirements.json']['sha256']==transport.REQUIREMENTS and
  members['inherited-qualification.json']['sha256']==transport.QUALIFICATION,
  'Inherited evidence changed')
 req,qual=parsed('exact-inherited-cohort-requirements.json'),parsed('inherited-qualification.json')
 expected=inherited_records(archive,req,qual)
 roots={ 'JainFirst.Pairwise.NativeRelativeContinuationSection'+s for s in
  ('FixedZero','CompactConstruction','CompactReferenceRetain') }
 source_binding={}
 for name,path in selected.items():
  if name.startswith('proof-source/'):
   rel=name.removeprefix('proof-source/')
   original=api.source(pin['proof'],rel)
   require(original==path.read_bytes(),'Frozen source mismatch')
   source_binding[rel]=transport.sha256(original)
 configs={'lean-toolchain','lakefile.toml','lake-manifest.json','tools/lean/ci.py'}
 require(set(source_binding)=={m.replace('.','/')+'.lean' for m in roots}|configs and
  source_binding['tools/lean/ci.py']==transport.COMMON,'Source inventory differs')
 validator=api.source(pin['helper'],'tools/lean/moving-sections-0d075/validate_compact.py')
 require(transport.sha256(validator)=='68e630812413c7f069fb3df757808e57e21edbc7b3f3464852b5faaade15f852' and
  selected['executed-validator.py'].read_bytes()==validator,'Executed compact validator differs')
 plan=parsed('common-strict-run/plan.json')
 source_map={m:source_binding[m.replace('.','/')+'.lean'] for m in roots}
 require(plan['source_commit']==pin['proof'] and plan['whole_project'] is False and
  plan['action'] is None and len(plan['roots'])==3 and set(plan['roots'])==roots and
  plan['audits']==[] and plan['source_sha256']==source_map and context['owned_roots_sha256']==source_map,
  'Explicit three-root diagnostic plan differs')
 name='diagnostic-roots.json'
 require(name in members and name not in selected,'Missing or duplicate diagnostic inventory')
 with tarfile.open(archive['raw_tar_path'],mode='r:') as original_tar:
  member=original_tar.getmember('evidence/'+name)
  require(member.isfile() and member.size<=transport.MAX_MEMBER,'Invalid diagnostic inventory member')
  with original_tar.extractfile(member) as stream:
   raw=stream.read(transport.MAX_MEMBER+1)
 require(len(raw)==members[name]['bytes'] and transport.sha256(raw)==members[name]['sha256'],
  'Diagnostic inventory changed')
 diagnostic_path=archive['raw_tar_path'].parent/'selected'/name
 with diagnostic_path.open('xb') as destination:
  destination.write(raw)
 selected[name]=diagnostic_path
 diagnostic=checked_json(diagnostic_path)
 require(diagnostic['source_commit']==pin['proof'] and diagnostic['audits']==[] and
  diagnostic['roots_sha256']==source_map,'Diagnostic root inventory differs')
 summary=parsed('strict-summary.json')
 require(summary['source_commit']==pin['proof'] and summary['common_helper_sha256']==transport.COMMON and
  summary['audit_executed'] is False,'Strict summary source or scope differs')
 results=parsed('common-strict-run/strict-results.json');rows=results['records']
 require(len(rows)==3 and {x['module'] for x in rows}==roots and results['audits']==[],
  'Strict record inventory differs')
 borrowed=parsed('common-strict-run/strict-inherited.json')
 require(borrowed['inputs_stable'] is True and len(borrowed['owned_roots'])==3 and
  set(borrowed['owned_roots'])==roots,'Borrowed stability or owned inventory differs')
 configs=[p for p in qual['original_inputs'] if p.endswith('/lean-toolchain')]
 require(len(configs)==1,'Ambiguous repository path')
 repo=configs[0].removesuffix('lean-toolchain')
 strict=repo+'.lean-ci/compact-0d075/evidence/common-strict-run/strict/'
 expected_borrowed={
  strict+m.replace('.','/')+s:{'source':repo+'.lake/build/lib/lean/'+m.replace('.','/')+s,
   'sha256':expected[(m,s)]} for m in req['selected_modules'] for s in transport.SUFFIXES}
 require(len(expected_borrowed)==14736 and borrowed['borrowed']==expected_borrowed,
  'Borrowed namespace differs or includes unqualified owned output')
 available={};outputs={};logs=set();core={};verified=[];imports=0
 for row in rows:
  m,status=row['module'],row['status']
  require(status in ('passed','failed','blocked-by-failed-owned-import'),'Unknown strict status')
  if status=='blocked-by-failed-owned-import':
   require(set(row)=={'module','status'},'Blocked record includes invocation');verified.append(row);continue
  require(row['source_sha256']==source_map[m] and row['compiler_sha256']==transport.COMPILER and
   row['inputs_stable'] is True,'Reached source/compiler/stability mismatch')
  cmd=row['compiler_command']
  require(row['command']==cmd and len(cmd)==9 and cmd[0].endswith('/bin/lean') and
   cmd[1:5]==['-DwarningAsError=true','-j1','-M6000','-o'] and
   cmd[5]==strict+m.replace('.','/')+'.olean' and cmd[6:8]==['-i',strict+m.replace('.','/')+'.ilean'] and
   cmd[8]==repo+m.replace('.','/')+'.lean','Compiler command differs')
  require(status==('passed' if row['exit_code']==0 else 'failed'),'Exit/status mismatch')
  for path,h in row['imports_sha256'].items():
   ident=part_id(path);imports+=1
   if ident[0] in roots:
    require(path==strict+ident[0].replace('.','/')+ident[1] and available.get(ident)==h,
     'Owned import is not earlier fresh passed output')
   elif path in expected_borrowed:
    require(expected_borrowed[path]['sha256']==h,'Borrowed import mismatch')
   elif path in qual['physical_artifacts']:
    require(expected.get(ident)==h and qual['physical_artifacts'][path]==h,'External import mismatch')
   else:
    require(ident[0]=='Init' and init_parts.get('Init'+ident[1])==h and
     path==cmd[0].removesuffix('/bin/lean')+'/lib/lean/Init'+ident[1],'Unqualified core import')
    require(path not in core or core[path]==h,'Core identity changed');core[path]=h
  log='common-strict-run/logs/'+m+'.log'
  require(log in members and members[log]['sha256']==row['log_sha256'],'Log mismatch')
  logs.add(log);family={'strict/'+m.replace('.','/')+s for s in transport.SUFFIXES}
  require(set(row['outputs_sha256'])<=family,'Unexpected output')
  for p,h in row['outputs_sha256'].items():
   name='common-strict-run/'+p
   require(name in members and members[name]['sha256']==h,'Output bytes mismatch');outputs[name]=h
  if status=='passed':
   require(set(row['outputs_sha256'])==family,'Missing successful output family')
   for s in transport.SUFFIXES:available[(m,s)]=row['outputs_sha256']['strict/'+m.replace('.','/')+s]
  verified.append({'module':m,'status':status,'exit_code':row['exit_code'],'inputs_stable':True,
   'source_sha256':row['source_sha256'],'log_sha256':row['log_sha256'],
   'elapsed_seconds':row['elapsed_seconds'],'imported_parts':len(row['imports_sha256']),
   'verified_output_parts':len(row['outputs_sha256'])})
 require({n for n in members if n.startswith('common-strict-run/strict/')}==set(outputs) and
  {n for n in members if n.startswith('common-strict-run/logs/')}==logs and len(core)==6,
  'Unrecorded output/log or missing core family')
 passed=all(r['status']=='passed' for r in rows)
 require(summary['status']==('passed' if passed else 'failed') and
  summary['exit_code']==(0 if passed else 1),'Aggregate mismatch')
 return {'schema':'jain-0d075-compact-trio-record-reconciliation/v1',
  'status':'provider-source-original-records-and-digests-reconciled',
  'run_id':pin['run'],'artifact_id':pin['artifact'],'source_commit':pin['proof'],
  'helper_commit':pin['helper'],'provider_zip_sha256':pin['zip_sha256'],'provider_zip_bytes':pin['bytes'],
  'inner_tar_sha256':archive['inner_tar_sha256'],'raw_tar_sha256':archive['raw_tar_sha256'],
  'regular_members_rehashed':archive['regular_members'],'source_bindings':source_binding,
  'executed_validator_sha256':transport.sha256(validator),'qualified_project_modules':2456,
  'qualified_parts':21054,'original_inherited_receipts_and_logs':2456,'original_inputs':24524,
  'borrowed_project_parts':14736,'core_imports_sha256':core,'reached_import_parts':imports,
  'verified_output_parts':len(outputs),'result_counts':dict(Counter(r['status'] for r in rows)),
  'records':verified,'audit_executed':False,
  'audit_compiler_status':'not-requested-research-diagnostic',
  'acceptance':'Research diagnostics only; no exhaustive declaration or axiom audit performed.'}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, required=True)
    parser.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    require(transport.digest_file(Path(transport.__file__)) == TRANSPORT_SHA256,
            "Reviewed transport primitive bytes differ")
    spec_raw = args.spec.read_bytes()
    spec = checked_json(args.spec)
    spec_check(spec)
    require(os.environ.get("GITHUB_REPOSITORY") == transport.REPO, "Hosted repository differs")
    run = os.environ.get("GITHUB_RUN_ID", "")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
    require(run.isdigit() and attempt.isdigit(), "Hosted publisher identity absent")
    branch = "codex/moving-current-evidence-0d075-" + run + "-" + attempt
    api = transport.Github(os.environ.pop("GH_TOKEN", ""))
    require(api.commit(spec["base_commit"])["tree"]["sha"] == spec["base_tree"],
            "Explicit proof base tree differs from commit")
    require(api.call("/git/ref/heads/" + branch, missing_ok=True) is None,
            "Unique destination evidence branch already exists")
    for pin in spec["runs"]:
        directory = PREFIX + "hosted-archive-" + str(pin["run"])
        require(api.entry(spec["base_commit"], directory) is None,
                "Requested current-run evidence directory already exists")
    assembler = api.blob(ASSEMBLER)
    api.scan(assembler)
    with tempfile.TemporaryDirectory(prefix="jain-current-evidence-0d075-") as temp:
        work = Path(temp)
        staged, reports = {}, []
        def stage(name, data):
            transport.safe_name(name)
            allowed = [PREFIX + "hosted-archive-" + str(p["run"]) + "/" for p in spec["runs"]]
            require(any(name.startswith(p) for p in allowed) and name not in staged,
                    "Duplicate or out-of-scope publication path")
            api.scan(data)
            target = work / "staged" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as output:
                output.write(data)
            staged[name] = {"path": target, **transport.blob_ids(data)}
        for pin in spec["runs"]:
            print("Authenticating original hosted run " + str(pin["run"]), flush=True)
            producer_run = api.call("/actions/runs/" + str(pin["run"]))
            require(producer_run["head_sha"] == pin["helper"] and
                    producer_run["status"] == "completed" and
                    producer_run["run_attempt"] == pin["attempt"], "Producer run identity differs")
            job = api.call("/actions/jobs/" + str(pin["job"]))
            require(job["run_id"] == pin["run"] and job["status"] == "completed",
                    "Complete job log producer differs")
            provider_zip = work / (str(pin["run"]) + ".zip")
            provider = api.download(pin, provider_zip)
            expanded = work / str(pin["run"])
            archive = transport.inspect_archive(api, pin, provider_zip, expanded, export=True)
            archive["raw_tar_path"] = expanded / "evidence.tar"
            verification = (verify_compact_run(api, pin, archive, spec["init_parts"])
                            if pin["run"] == 48449911444 else
                            verify_run(api, pin, archive, spec["init_parts"]))
            directory = PREFIX + "hosted-archive-" + str(pin["run"]) + "/"
            parts = []
            with provider_zip.open("rb") as source:
                for number in range((pin["bytes"] + transport.CHUNK - 1) // transport.CHUNK):
                    data = source.read(transport.CHUNK)
                    name = "evidence.zip.part-" + str(number).zfill(3)
                    parts.append({"index": number, "name": name, **transport.blob_ids(data)})
                    stage(directory + name, data)
                require(not source.read(1), "ZIP chunking leaves trailing bytes")
            manifest = {"schema": "jain-0d075-exact-provider-zip-chunks/v1",
                "run_id": pin["run"], "provider": provider, "proof_source_commit": pin["proof"],
                "helper_commit": pin["helper"], "inner_tar_sha256": archive["inner_tar_sha256"],
                "parts": parts, "regular_members": archive["regular_members"],
                "result_counts": verification["result_counts"],
                "audit_compiler_status": verification["audit_compiler_status"],
                "acceptance": "Transport only; independent declaration and axiom-audit gates remain separate."}
            stage(directory + "manifest.json", transport.canonical(manifest))
            stage(directory + "assemble-provider-zip.py", assembler)
            stage(directory + "verification.json", transport.canonical(verification))
            stage(directory + "provider-metadata.json", transport.canonical(provider))
            stage(directory + "producer-run-metadata.json", transport.canonical(producer_run))
            stage(directory + "producer-job-metadata.json", transport.canonical(job))
            job_log = api.blob(pin["job_log_blob"])
            stage(directory + "provider-complete-job.log", job_log)
            stage(directory + "job-log-receipt.json", transport.canonical({
                "run_id": pin["run"], "job_id": pin["job"], "source_git_blob": pin["job_log_blob"],
                **transport.blob_ids(job_log),
                "note": "Exact previously retrieved complete provider job log bytes; no normalization."}))
            stage(directory + "archive-members.json", transport.canonical({
                k: v for k, v in archive.items() if k not in ("selected", "raw_tar_path")}))
            for name, path in archive["selected"].items():
                stage(directory + "extracted/" + name, path.read_bytes())
            stage(directory + "publisher-source.py", Path(__file__).read_bytes())
            stage(directory + "reviewed-transport.py", Path(transport.__file__).read_bytes())
            stage(directory + "run-spec.json", spec_raw)
            stage(directory + "README.md", (
                "# Exact hosted evidence for run " + str(pin["run"]) + "\n\n"
                "The numbered chunks preserve the original provider ZIP without recompression. "
                "Use assemble-provider-zip.py with manifest.json to authenticate reconstruction. "
                "archive-members.json binds every original TAR member, including inherited receipts, "
                "logs, and fresh compiler bodies retained inside the original ZIP. The extracted files "
                "are unchanged original source, plan, receipt, qualification, and compiler-log bytes.\n\n"
                "verification.json records immutable producer/source binding and exact original "
                "receipt/import/log/output reconciliation. Failed and blocked roots remain recorded. "
                "Even a passed audit compiler status requires separate independent actual-origin, "
                "declaration-contract, and recursive axiom reconciliation. This publisher runs no Lean "
                "and changes no proof source, compiler checker, or existing branch.\n").encode())
            report = {"run_id": pin["run"], "provider": provider,
                "inner_tar_sha256": archive["inner_tar_sha256"], "parts": len(parts),
                "result_counts": verification["result_counts"],
                "audit_compiler_status": verification["audit_compiler_status"]}
            reports.append(report)
            stage(directory + "transfer-state.json", transport.canonical({
                "schema": "jain-0d075-current-exact-transport/v1", "complete": True,
                "base_commit": spec["base_commit"], "base_tree": spec["base_tree"],
                "destination_branch": branch, "publisher_run_id": run, "publisher_attempt": attempt,
                "run_spec_sha256": transport.sha256(spec_raw), "verified_run": report,
                "acceptance": "Transport and original-record reconciliation only."}))
            local_index = {name.removeprefix(directory): {k: v for k, v in row.items() if k != "path"}
                           for name, row in sorted(staged.items()) if name.startswith(directory)}
            stage(directory + "publication-files.json", transport.canonical({
                "schema": "jain-0d075-current-run-publication-files/v1", "files": local_index,
                "note": "This index omits itself. All identities describe exact bytes."}))
        if not args.publish:
            print(json.dumps({"status": "verified-without-Git-mutations",
                              "staged_files": len(staged), "runs": reports}))
            return
        changes = {}
        # All selected runs pass source/record/archive gates before any Git write.
        for number, (name, row) in enumerate(sorted(staged.items()), 1):
            data = row["path"].read_bytes()
            require(transport.blob_ids(data) == {k: row[k] for k in
                    ("bytes", "sha256", "git_blob_sha1", "git_blob_sha256")},
                    "Staged bytes changed before Git publication")
            changes[name] = api.ensure_blob(data)[0]
            print("Verified Git blob " + str(number) + "/" + str(len(staged)), flush=True)
        tree = api.call("/git/trees", {"base_tree": spec["base_tree"], "tree": [
            {"path": path, "mode": "100644", "type": "blob", "sha": sha}
            for path, sha in sorted(changes.items())]})
        require(transport.HEX40.fullmatch(tree.get("sha", "")), "Created tree identity absent")
        transport.verify_tree_delta(api, spec["base_tree"], tree["sha"], changes)
        commit = api.call("/git/commits", {
            "message": "Preserve exact round-nine and compact diagnostic evidence [skip ci]",
            "tree": tree["sha"], "parents": [spec["base_commit"]]})
        check = api.commit(commit["sha"])
        require(check["tree"]["sha"] == tree["sha"] and
                [x["sha"] for x in check["parents"]] == [spec["base_commit"]],
                "Created evidence commit parent/tree differs")
        require(api.call("/git/ref/heads/" + branch, missing_ok=True) is None,
                "Unique destination appeared before publication")
        ref = "refs/heads/" + branch
        created = api.call("/git/refs", {"ref": ref, "sha": commit["sha"]})
        require(created["ref"] == ref and created["object"]["sha"] == commit["sha"] and
                api.call("/git/ref/heads/" + branch)["object"]["sha"] == commit["sha"],
                "New isolated evidence ref readback differs")
        print(json.dumps({"status": "complete-exact-current-transport", "branch": branch,
                          "commit": commit["sha"], "tree": tree["sha"],
                          "source_parent": spec["base_commit"], "files": len(staged),
                          "new_blobs": api.created_blobs, "runs": reports,
                          "acceptance": "No theorem or axiom-audit acceptance is implied."}))

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        if isinstance(error, transport.Rejected):
            print("Current evidence publication rejected: " + str(error), file=sys.stderr)
        else:
            print("Current evidence publication stopped with " + type(error).__name__, file=sys.stderr)
        raise SystemExit(1)
