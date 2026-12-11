"""Read-only contract inspection of the independently reconstructed kernel DAGs.

This is an inspection aid, not a Lean checker or a replacement for the full
serialized tables. It preserves those tables and records their node locators.
"""
import hashlib
import json
from functools import lru_cache
from pathlib import Path

BASE = Path(__file__).resolve().parent
DATA = BASE / "referee-dag-readback-0714898f"


class TypeGraph:
    def __init__(self, path):
        self.path = path
        self.data = json.loads(path.read_text())
        self.tables = self.data["tables"]
        self.e = self.tables["expr"]
        self.names = []
        for n in self.tables["name"]:
            if n["tag"] == "anonymous":
                name = ""
            else:
                parent = self.names[int(n["parent"])]
                part = self.tables["string"][int(n["string"])] if n["tag"] == "str" else "#" + n["number"]
                name = parent + ("." if parent else "") + part
            self.names.append(name)
        self.binders = []
        node = int(self.data["root"]["root"])
        while self.e[node]["tag"] == "forallE":
            n = self.e[node]
            self.binders.append({"position": len(self.binders), "name": self.names[int(n["name"])],
                "binder": n["binder"], "domain": int(n["domain"]), "node": node})
            node = int(n["body"])
        self.conclusion = node

    def application(self, i):
        args = []
        while self.e[i]["tag"] == "app":
            args.append(int(self.e[i]["arg"]))
            i = int(self.e[i]["fn"])
        return i, list(reversed(args))

    def symbol(self, i, outer_count, depth=0):
        n = self.e[i]
        if n["tag"] == "const":
            return self.names[int(n["name"])]
        if n["tag"] == "bvar":
            index = int(n["index"])
            return "local[" + str(index) + "]" if index < depth else self.binders[outer_count - 1 - (index - depth)]["name"]
        return n["tag"] + "@" + str(i)

    def app_view(self, i, outer_count, depth=0):
        h, args = self.application(i)
        return {"node": i, "head": self.symbol(h, outer_count, depth),
                "args": [{"node": a, "head": self.symbol(self.application(a)[0], outer_count, depth)} for a in args]}

    @lru_cache(None)
    def structural_hash(self, i, outer_count, depth=0):
        n = self.e[i]
        tag = n["tag"]
        if tag == "bvar":
            index = int(n["index"])
            item = [tag, "local", index] if index < depth else [tag, "outer", outer_count - 1 - (index - depth)]
        elif tag == "app":
            item = [tag, self.structural_hash(int(n["fn"]), outer_count, depth), self.structural_hash(int(n["arg"]), outer_count, depth)]
        elif tag in ("lam", "forallE"):
            item = [tag, self.names[int(n["name"])], n["binder"], self.structural_hash(int(n["domain"]), outer_count, depth), self.structural_hash(int(n["body"]), outer_count, depth + 1)]
        elif tag == "letE":
            item = [tag, self.names[int(n["name"])], n["nondep"], self.structural_hash(int(n["type"]), outer_count, depth), self.structural_hash(int(n["value"]), outer_count, depth), self.structural_hash(int(n["body"]), outer_count, depth + 1)]
        elif tag == "proj":
            item = [tag, self.names[int(n["name"])], n["index"], self.structural_hash(int(n["struct"]), outer_count, depth)]
        else:
            # Within one payload table the exact literal IDs retain Name/Level/String identity.
            item = n
        return hashlib.sha256(json.dumps(item, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    def children(self, i):
        n = self.e[i]
        if n["tag"] == "app": return [int(n["fn"]), int(n["arg"])]
        if n["tag"] in ("lam", "forallE"): return [int(n["domain"]), int(n["body"])]
        if n["tag"] == "letE": return [int(n[k]) for k in ("type", "value", "body")]
        if n["tag"] == "proj": return [int(n["struct"])]
        return []

    def constants(self, i):
        todo, seen, result = [i], set(), set()
        while todo:
            j = todo.pop()
            if j in seen: continue
            seen.add(j)
            if self.e[j]["tag"] == "const": result.add(self.names[int(self.e[j]["name"])])
            todo.extend(self.children(j))
        return sorted(result)

    def result(self):
        return {"payload": self.data["root"]["payload"], "name": self.names[int(self.data["root"]["declaration"])],
            "owner": self.names[int(self.data["root"]["owner"])], "counts": self.data["root"]["counts"],
            "binders": [dict(b, domain_head=self.app_view(b["domain"], b["position"])["head"]) for b in self.binders],
            "conclusion": self.app_view(self.conclusion, len(self.binders)),
            "constants": self.constants(int(self.data["root"]["root"]))}

    def core_view(self, i, outer_count, depth=0):
        """Small semantic application view; omitted typeclass arguments stay in tables."""
        n = self.e[i]
        if n["tag"] in ("bvar", "const"):
            return self.symbol(i, outer_count, depth)
        if n["tag"] == "lam":
            return {"lambda": self.names[int(n["name"])], "domain_node": n["domain"],
                "body": self.core_view(int(n["body"]), outer_count, depth + 1)}
        h, args = self.application(i)
        name = self.symbol(h, outer_count, depth)
        if name == "Prod.mk":
            return [self.core_view(a, outer_count, depth) for a in args[-2:]]
        if name in ("Prod.fst", "Prod.snd"):
            return {name: self.core_view(args[-1], outer_count, depth)}
        if name == "OfNat.ofNat": return {"numeral": self.e[args[-2]]["value"], "type_node": args[0]}
        if self.e[h]["tag"] == "bvar":
            return {"apply": name, "arguments": [self.core_view(a, outer_count, depth) for a in args]}
        return self.app_view(i, outer_count, depth)


def main():
    graphs = [TypeGraph(p) for p in sorted(DATA.glob("payload-*.json"))]
    out = {"scope": "Independent finite inspection locators; full literal type graphs remain in the accompanying payload files.",
           "payloads": [g.result() for g in graphs]}
    geo = graphs[18]
    bs = {b["name"]: b for b in geo.binders}
    gh = bs["hGeo"]
    hyp = geo.e[gh["domain"]]
    con = geo.e[geo.conclusion]
    assert hyp["tag"] == con["tag"] == "letE"
    same_section = geo.structural_hash(int(hyp["value"]), gh["position"]) == geo.structural_hash(int(con["value"]), len(geo.binders))
    same_section_type = geo.structural_hash(int(hyp["type"]), gh["position"]) == geo.structural_hash(int(con["type"]), len(geo.binders))
    input_b, output_b = bs["input"], bs["output"]
    same_carrier = geo.structural_hash(input_b["domain"], input_b["position"]) == geo.structural_hash(output_b["domain"], output_b["position"])
    out["final_geometric_type"] = {
        "outer_binders": [b["name"] for b in geo.binders],
        "hGeo_let_node": gh["domain"], "conclusion_let_node": geo.conclusion,
        "same_literal_section_after_outer_binder_index_alignment": same_section,
        "same_literal_section_type_after_outer_binder_index_alignment": same_section_type,
        "same_complete_input_output_chord_carrier_after_outer_binder_index_alignment": same_carrier,
        "hGeo_section": geo.app_view(int(hyp["value"]), gh["position"]),
        "conclusion_section": geo.app_view(int(con["value"]), len(geo.binders)),
        "hGeo_body": geo.app_view(int(hyp["body"]), gh["position"], 1),
        "conclusion_body": geo.app_view(int(con["body"]), len(geo.binders), 1),
        "extra_state_Fredholm_binder": "hFred" in bs,
        "stage_domain": geo.app_view(bs["s"]["domain"], bs["s"]["position"]),
    }
    gh_body_head, gh_body_args = geo.application(int(hyp["body"]))
    assert geo.symbol(gh_body_head, gh["position"], 1) == "ContinuousLinearMap.IsFredholm"
    gh_fd_head, gh_fd_args = geo.application(gh_body_args[-1])
    con_body_head, con_body_args = geo.application(int(con["body"]))
    assert geo.symbol(con_body_head, len(geo.binders), 1) == "Function.Surjective"
    con_coe_head, con_coe_args = geo.application(con_body_args[-1])
    assert geo.symbol(con_coe_head, len(geo.binders), 1) == "DFunLike.coe"
    con_fd_head, con_fd_args = geo.application(con_coe_args[-1])
    assert geo.symbol(gh_fd_head, gh["position"], 1) == geo.symbol(con_fd_head, len(geo.binders), 1) == "fderiv"
    _, gh_domain_args = geo.application(gh_fd_args[2])
    _, con_domain_args = geo.application(con_fd_args[2])
    out["final_geometric_type"]["derivatives"] = {
        "hGeo_function": geo.core_view(gh_fd_args[-2], gh["position"], 1),
        "hGeo_point": geo.core_view(gh_fd_args[-1], gh["position"], 1),
        "conclusion_function": geo.core_view(con_fd_args[-2], len(geo.binders), 1),
        "conclusion_point": geo.core_view(con_fd_args[-1], len(geo.binders), 1),
        "same_state_type_after_binder_alignment": geo.structural_hash(gh_domain_args[0], gh["position"], 1) == geo.structural_hash(con_domain_args[0], len(geo.binders), 1),
        "same_target_type_after_binder_alignment": geo.structural_hash(gh_fd_args[6], gh["position"], 1) == geo.structural_hash(con_fd_args[6], len(geo.binders), 1),
        "hGeo_geometric_parameter": geo.symbol(gh_domain_args[1], gh["position"], 1),
        "conclusion_parameter_type": geo.app_view(con_domain_args[1], len(geo.binders), 1),
    }
    (BASE / "independent-kernel-contract-inspection.json").write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"payloads": len(graphs), "geometric_checks": {k: v for k, v in out["final_geometric_type"].items() if isinstance(v, bool)}}, indent=2))


if __name__ == "__main__": main()
