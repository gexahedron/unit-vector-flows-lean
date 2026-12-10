import importlib.util,json,pathlib,tempfile,copy,py_compile,os,subprocess
p=pathlib.Path("/tmp/b80f-publication-draft/publish.py")
py_compile.compile(str(p),doraise=True)
spec=importlib.util.spec_from_file_location("b80f_draft",p)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
pins=json.loads(pathlib.Path("/tmp/b80f-publication-draft/pins.disabled.json").read_text())
patch=json.loads(pathlib.Path("/tmp/b80f-conditional-node-patch-candidate.json").read_text())
checks=[]
def rejects(name,f):
 try:f()
 except (ValueError,KeyError,TypeError) as e:checks.append({"case":name,"rejected":True,"reason":str(e)});return
 raise AssertionError(name+" unexpectedly passed")
rejects("disabled pins",lambda:m.activation(pins,patch))
enabled=copy.deepcopy(pins);enabled["enabled"]=True
rejects("draft node patch",lambda:m.activation(enabled,patch))
unset=copy.deepcopy(patch);unset.update(schema="jain-b80f-conditional-node-publication/v1",draftOnly=False,publishable=True)
rejects("unset acceptance/source pins",lambda:m.activation(enabled,unset))
with tempfile.TemporaryDirectory(prefix="b80f-disabled-publisher-") as d:
 root=pathlib.Path(d);f=root/"pins.json";f.write_text(json.dumps(pins));before=list(root.iterdir())
 rejects("disabled preparation before missing final patch or Git",lambda:m.prepare(root,f))
 assert list(root.iterdir())==before
rejects("duplicate JSON keys",lambda:m.unique([("x",1),("x",2)]))
with tempfile.TemporaryDirectory(prefix="b80f-draft-path-") as d:
 rejects("escaping repository path",lambda:m.safe(pathlib.Path(d),"../outside"))
with tempfile.TemporaryDirectory(prefix="b80f-publication-diff-") as d:
 repo=pathlib.Path(d)
 env=os.environ.copy();env.update(GIT_AUTHOR_NAME="Synthetic publication test",GIT_AUTHOR_EMAIL="test@example.invalid",
                                 GIT_COMMITTER_NAME="Synthetic publication test",GIT_COMMITTER_EMAIL="test@example.invalid")
 def g(*args):return subprocess.check_output(["git",*args],cwd=repo,env=env,text=True).strip()
 g("init","-q")
 peer=repo/"blueprint/peer-history.json";peer.parent.mkdir();peer.write_text("peer preserved\n"*80)
 g("add",".");g("commit","-qm","synthetic original peer")
 base=g("rev-parse","HEAD")
 inputs=[".github/workflows/relative-chart-cover-publication-b80f.yml",
         "docs/validation/relative-homotopy-chart-cover-b80f/publication/publish.py"]
 for name in inputs:
  f=repo/name;f.parent.mkdir(parents=True,exist_ok=True);f.write_text("synthetic owned input\n")
 g("add",".");g("commit","-qm","synthetic owned preparation")
 own=g("rev-parse","HEAD")
 m.checked_publication_inputs(repo,base,inputs)
 checks.append({"case":"exact owned preparation paths","passed":True})
 peer.write_text("peer changed\n")
 g("add",".");g("commit","-qm","synthetic forbidden peer edit")
 rejects("peer preparation edit",lambda:m.checked_publication_inputs(repo,base,inputs))
 g("checkout","-qb","rename-case",own)
 target="docs/validation/relative-homotopy-chart-cover-b80f/publication/renamed-peer.json"
 g("mv","blueprint/peer-history.json",target);g("commit","-qm","synthetic forbidden peer rename")
 rejects("peer renamed into owned path",lambda:m.checked_publication_inputs(repo,base,inputs+[target]))
 delta=g("diff","--no-renames","--name-only",base,"HEAD").splitlines()
 assert "blueprint/peer-history.json" in delta and target in delta
 checks.append({"case":"rename diff exposes both original and destination paths","passed":True,"paths":delta})
print(json.dumps({"syntax":"pass","guards":checks,"scope":"Inactive source guards and isolated synthetic Git history only; no real repository metadata, builder, Lean, network, branch publication or status promotion executed."},indent=2))
