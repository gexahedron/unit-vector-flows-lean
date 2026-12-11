function exerciseCompactGeometry35Validator(validate, inventory) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const marker="CONTINUATION_LEVEL_CLASS_COMPACT_GEOMETRY_B88D";
  const owners=inventory.modules.map(m=>m.module);
  const audit="JainFirst.Unconditional.ContinuationLevelClass.ConservationCompactGeometryB88dAudit";
  const commit="f".repeat(40),repo="/repo",run=repo+"/.lean-ci/runs/fixture";
  const checks=Object.fromEntries(inventory.modules.map(m=>[m.module,{blob_sha:m.sha,sha256:m.source_sha256,source_commit:commit}]));
  checks[audit]={blob_sha:"a".repeat(40),sha256:"b".repeat(64),source_commit:commit};
  const pubs=inventory.required_public_heads.map((r,i)=>({name:r.name,module:r.owner,
    kind:r.kind==="def"||r.kind==="abbrev"?"definition":r.kind,level_parameters:i%3?[]:["u"],
    type:r.source_statement,type_fingerprint:(18446744073709551615n-BigInt(i)).toString()}));
  const ax=pubs.map(r=>({...r,private:false,exported:true,required_public:true,
    axioms:["propext","Classical.choice","Quot.sound"]}));
  const authoredPrivate = inventory.explicit_private_declarations[0];
  const privateUserName = "JainFirst.Unconditional.ContinuationBubbles." + authoredPrivate.short_name;
  const privateActualName = index => "_private." + authoredPrivate.owner + "." + index + "." + privateUserName;
  ax.push({name:privateActualName(37),module:authoredPrivate.owner,kind:"theorem",
    type:"synthetic closed private theorem type",type_fingerprint:"137",private:true,
    exported:false,required_public:false,axioms:[]});
  for(let i=0;i<owners.length;i++)ax.push({name:"_private."+owners[i]+".0.helper",module:owners[i],
    kind:"theorem",type:"True",type_fingerprint:String(i+123),private:true,exported:false,
    required_public:false,axioms:i%2?[]:["propext"]});
  ax.push({name:"_private."+owners[0]+".0.affineFootprint.eq_1",module:owners[0],kind:"theorem",
    type:"True",type_fingerprint:"99",private:true,exported:true,required_public:false,axioms:[]});
  ax.push({name:owners[1]+".match_1",module:owners[1],kind:"definition",type:"Prop → Prop",
    type_fingerprint:"100",private:false,exported:true,required_public:false,axioms:["Classical.choice"]});
  const contracts=inventory.material_contract_definitions.map((r,i)=>({name:r.name,module:r.owner,
    body:r.source_declaration,body_fingerprint:(9007199254740993n+BigInt(i)).toString()}));
  const summary=rs=>({declarations:rs.length,private:rs.filter(x=>x.private).length,
    exported:rs.filter(x=>x.exported).length,required_public:rs.filter(x=>x.required_public).length,
    required_theorems:rs.filter(x=>x.required_public&&x.kind==="theorem").length,
    required_definitions:rs.filter(x=>x.required_public&&x.kind==="definition").length,
    required_inductives:0,distinct_axioms:[...new Set(rs.flatMap(x=>x.axioms))]});
  const records=[];
  for(const p of pubs){records.push({kind:"PUBLIC",value:p});const c=contracts.find(x=>x.name===p.name);
    if(c)records.push({kind:"CONTRACT",value:c});}
  for(const o of owners){const rows=ax.filter(a=>a.module===o);
    records.push(...rows.map(value=>({kind:"AXIOMS",value})),{kind:"ORIGIN",value:{module:o,...summary(rows)}});}
  records.push({kind:"TOTAL",value:{modules:35,...summary(ax),
    allowed_axioms:["propext","Classical.choice","Quot.sound"]}});
  const plan={action:"continuation-maps--level-class-conservation",source_commit:commit,
    roots:[...owners,audit],audits:[audit],
    source_sha256:Object.fromEntries(Object.entries(checks).map(([k,v])=>[k,v.sha256]))};
  const path=m=>m.replaceAll(".","/")+".lean";
  const driver="+ lake env /python /repo/tools/lean/ci.py --repo /repo --state /repo/.lean-ci _strict --plan "+
    run+"/plan.json --run "+run+" --memory-mib 10000";
  const commands=[...owners,audit].map(m=>"+ /repo/.lean-ci/toolchains/pin/bin/lean -DwarningAsError=true "+
    "-j1 -M10000 -o "+run+"/strict/"+path(m).replace(/\.lean$/,".olean")+" -i "+
    run+"/strict/"+path(m).replace(/\.lean$/,".ilean")+" /repo/"+path(m));
  const encode=v=>JSON.stringify(v).replace(/"(type_fingerprint|body_fingerprint)":"([0-9]+)"/g,'"$1":$2');
  const line=r=>marker+"_"+r.kind+" "+encode(r.value);
  const original={plan,driver,commands,records};
  const render=f=>"\uFEFF"+JSON.stringify(f.plan,null,2)+"\n"+original.records.map(line).join("\n")+
    "\nBuild completed successfully\n"+f.driver+"\n"+f.commands.join("\n")+"\n"+
    f.records.map(line).join("\n")+"\n##[group]Run actions/cache/save@v4\n";
  const result=[], base=render(original);
  const attempt=(name,shouldPass,fn)=>{
    let passed=false,error,out;
    try{out=fn();passed=true;}catch(e){error=String(e.message||e);}
    if(passed!==shouldPass)throw Error("Fixture expectation failed: "+name+"; "+(error||"unexpected PASS"));
    result.push({name,expected:shouldPass?"PASS":"REJECT",actual:passed?"PASS":"REJECT",error});
    return out;
  };
  const good=attempt("complete 35-owner fixture",true,()=>validate(base,inventory,checks,"success",commit));
  if(good.groups.PUBLIC[0].type_fingerprint!=="18446744073709551615" ||
      good.material_contracts[0].body_fingerprint!=="9007199254740993")
    throw Error("Exact UInt64 token was rounded");
  attempt("BOM and timestamp-prefixed raw",true,()=>validate("\uFEFF"+base.replace(/^\uFEFF/,"")
    .split("\n").map(x=>"2026-12-11T00:00:00.0000000Z "+x).join("\n"),inventory,checks,"success",commit));
  attempt("info-prefixed fresh audit rows",true,()=>validate(base.replaceAll("\n"+marker,
    "\ninfo: "+path(audit)+":99:0: "+marker),inventory,checks,"success",commit));
  const canonical=clone(inventory);
  canonical.required_public_heads.forEach(r=>{if(r.kind==="def")r.kind="definition";});
  canonical.material_contract_definitions.forEach(r=>{r.kind="definition";});
  attempt("normalized definition inventory",true,()=>validate(base,canonical,checks,"success",commit));
  const nonzeroPrivate=clone(original);
  nonzeroPrivate.records.find(r=>r.kind==="AXIOMS"&&r.value.name===privateActualName(37)).value.name=privateActualName(17);
  attempt("discovered private index17",true,()=>validate(render(nonzeroPrivate),inventory,checks,"success",commit));
  const privateExported=clone(original);
  privateExported.records.find(r=>r.kind==="AXIOMS"&&r.value.name===privateActualName(37)).value.exported=true;
  privateExported.records.find(r=>r.kind==="ORIGIN"&&r.value.module===authoredPrivate.owner).value.exported++;
  privateExported.records.find(r=>r.kind==="TOTAL").value.exported++;
  attempt("authored private may also be exported",true,()=>validate(render(privateExported),inventory,checks,"success",commit));
  const reject=(name,modify)=>{
    const f=clone(original),iv=clone(inventory),sc=clone(checks);
    let status="success",head=commit,rawTransform=x=>x;
    const control={f,iv,sc,setStatus:x=>{status=x;},setCommit:x=>{head=x;},
      transform:x=>{rawTransform=x;}};
    modify(control);
    attempt(name,false,()=>validate(rawTransform(render(f)),iv,sc,status,head));
  };
  const first=(f,k)=>f.records.find(r=>r.kind===k).value;
  const drop=(f,k)=>{f.records.splice(f.records.findIndex(r=>r.kind===k),1);};
  reject("compiler step failed",x=>x.setStatus("failure"));
  reject("no bound expected commit",x=>x.setCommit(undefined));
  reject("wrong expected commit",x=>x.setCommit("e".repeat(40)));
  reject("wrong logged commit",({f})=>{f.plan.source_commit="d".repeat(40);});
  reject("wrong plan roots",({f})=>{f.plan.roots.pop();});
  reject("wrong plan audit",({f})=>{f.plan.audits=[];});
  reject("missing plan source hash",({f})=>{delete f.plan.source_sha256[owners[0]];});
  reject("changed plan source hash",({f})=>{f.plan.source_sha256[owners[0]]="0".repeat(64);});
  reject("duplicate logged plan",x=>x.transform(raw=>JSON.stringify(original.plan,null,2)+"\n"+raw));
  reject("missing strict driver",({f})=>{f.driver="# omitted";});
  reject("duplicate strict driver",({f})=>{f.driver+="\n"+driver;});
  reject("missing actual compiler root",({f})=>{f.commands.pop();});
  reject("duplicate actual compiler root",({f})=>{f.commands[1]=f.commands[0];});
  reject("extra actual compiler command",({f})=>{f.commands.push(f.commands[0]);});
  reject("audit before owner compiles",({f})=>{[f.commands[0],f.commands[35]]=[f.commands[35],f.commands[0]];});
  reject("warnings not errors",({f})=>{f.commands[0]=f.commands[0].replace("-DwarningAsError=true","-DwarningAsError=false");});
  reject("strict flag overridden",({f})=>{f.commands[0]=f.commands[0].replace("-DwarningAsError=true","-DwarningAsError=true -DwarningAsError=false");});
  reject("wrong fresh object namespace",({f})=>{f.commands[0]=f.commands[0].replace("/strict/","/cached/");});
  reject("wrong interface namespace",({f})=>{f.commands[0]=f.commands[0].replace("-i "+run,"-i /other");});
  reject("changed compiler binary",({f})=>{f.commands[0]=f.commands[0].replace("/pin/bin/lean","/other/bin/lean");});
  reject("unapproved shell command",({f})=>{f.commands[0]="+ echo cached";});
  reject("wrong driver run namespace",({f})=>{f.driver=f.driver.replace("--run "+run,"--run /unrelated");});
  reject("cached-only audit cannot count",({f})=>{f.records=[];});
  reject("audit row before actual fresh audit",({f})=>{f.commands.unshift(line(f.records[0]));});
  reject("warning in fresh phase",({f})=>{f.driver+="\nwarning: test";});
  reject("Lean path warning in fresh phase",({f})=>{f.driver+="\nJainFirst/Test.lean:1:2: warning: test";});
  reject("GitHub error in fresh phase",({f})=>{f.driver+="\n##[error]test";});
  reject("missing public row",({f})=>drop(f,"PUBLIC"));
  reject("duplicate public row",({f})=>{f.records.push(clone(f.records[0]));});
  reject("wrong public owner",({f})=>{first(f,"PUBLIC").module=owners[1];});
  reject("wrong public kind",({f})=>{first(f,"PUBLIC").kind="definition";});
  reject("missing universe inventory",({f})=>{delete first(f,"PUBLIC").level_parameters;});
  reject("duplicate universe parameter",({f})=>{first(f,"PUBLIC").level_parameters=["u","u"];});
  reject("truncated public type",({f})=>{first(f,"PUBLIC").type="∀ x, ⋯";});
  reject("public actual-origin type mismatch",({f})=>{first(f,"PUBLIC").type+=" → False";});
  reject("UInt64 overflow",({f})=>{first(f,"PUBLIC").type_fingerprint="18446744073709551616";});
  reject("negative fingerprint",({f})=>{first(f,"PUBLIC").type_fingerprint="-1";});
  reject("noninteger fingerprint",({f})=>{first(f,"PUBLIC").type_fingerprint="1.5";});
  reject("noncanonical fingerprint",({f})=>{first(f,"PUBLIC").type_fingerprint="01";});
  reject("missing contract",({f})=>drop(f,"CONTRACT"));
  reject("duplicate contract",({f})=>{f.records.push(clone(f.records.find(r=>r.kind==="CONTRACT")));});
  reject("substituted material name",({f})=>{first(f,"CONTRACT").name=pubs[0].name;});
  reject("wrong material owner",({f})=>{first(f,"CONTRACT").module=owners[0];});
  reject("missing full material body",({f})=>{first(f,"CONTRACT").body="";});
  reject("truncated material body",({f})=>{first(f,"CONTRACT").body="fun x => ⋯";});
  reject("overflow material fingerprint",({f})=>{first(f,"CONTRACT").body_fingerprint="18446744073709551616";});
  reject("optional material type mismatch",({f})=>{first(f,"CONTRACT").type="False";});
  reject("optional material kind mismatch",({f})=>{first(f,"CONTRACT").kind="theorem";});
  reject("missing actual public declaration",({f})=>drop(f,"AXIOMS"));
  reject("duplicate actual origin",({f})=>{f.records.push(clone(f.records.find(r=>r.kind==="AXIOMS")));});
  reject("unknown actual owner",({f})=>{first(f,"AXIOMS").module="Unowned.Module";});
  reject("new origin axiom",({f})=>{first(f,"AXIOMS").kind="axiom";});
  reject("required public marked private",({f})=>{first(f,"AXIOMS").private=true;});
  reject("required public not exported",({f})=>{first(f,"AXIOMS").exported=false;});
  reject("wrong required-public flag",({f})=>{first(f,"AXIOMS").required_public=false;});
  reject("malformed visibility flag",({f})=>{first(f,"AXIOMS").private="false";});
  reject("truncated actual type",({f})=>{first(f,"AXIOMS").type="⋯";});
  reject("foreign recursive axiom",({f})=>{first(f,"AXIOMS").axioms.push("sorryAx");});
  reject("duplicate recursive axiom",({f})=>{first(f,"AXIOMS").axioms.push("propext");});
  reject("omitted private actual-origin record",({f})=>{
    f.records.splice(f.records.findIndex(r=>r.kind==="AXIOMS"&&r.value.private&&!r.value.exported),1);});
  reject("missing origin summary",({f})=>drop(f,"ORIGIN"));
  reject("duplicate origin summary",({f})=>{f.records.push(clone(f.records.find(r=>r.kind==="ORIGIN")));});
  reject("wrong origin declaration count",({f})=>{first(f,"ORIGIN").declarations++;});
  reject("wrong origin private count",({f})=>{first(f,"ORIGIN").private++;});
  reject("wrong origin exported count",({f})=>{first(f,"ORIGIN").exported++;});
  reject("wrong origin definition count",({f})=>{first(f,"ORIGIN").required_definitions++;});
  reject("wrong origin axiom union",({f})=>{first(f,"ORIGIN").distinct_axioms=[];});
  reject("unsafe origin count",({f})=>{first(f,"ORIGIN").declarations="9007199254740993";});
  reject("missing TOTAL",({f})=>drop(f,"TOTAL"));
  reject("duplicate TOTAL",({f})=>{f.records.push(clone(f.records.at(-1)));});
  reject("TOTAL before remaining records",({f})=>{const t=f.records.pop();f.records.unshift(t);});
  reject("wrong total modules",({f})=>{first(f,"TOTAL").modules=34;});
  reject("wrong total declarations",({f})=>{first(f,"TOTAL").declarations++;});
  reject("wrong total definitions",({f})=>{first(f,"TOTAL").required_definitions=0;});
  reject("wrong total axiom union",({f})=>{first(f,"TOTAL").distinct_axioms=[];});
  reject("weakened allowed axiom set",({f})=>{first(f,"TOTAL").allowed_axioms.push("sorryAx");});
  reject("incomplete source check inventory",({sc})=>{delete sc[owners[0]];});
  reject("changed executed source blob",({sc})=>{sc[owners[0]].blob_sha="e".repeat(40);});
  reject("changed executed source hash",({sc})=>{sc[owners[0]].sha256="e".repeat(64);});
  reject("wrong executed source-check commit",({sc})=>{sc[owners[0]].source_commit="e".repeat(40);});
  reject("wrong source owner count",({iv})=>{iv.modules.pop();});
  reject("wrong source public count",({iv})=>{iv.required_public_heads.pop();});
  reject("omitted source material contract",({iv})=>{iv.material_contract_definitions.pop();});
  reject("substituted source material contract",({iv})=>{iv.material_contract_definitions[0].name=pubs[0].name;});
  reject("owner public source list differs",({iv})=>{iv.modules[0].publicHeads=[];});
  reject("duplicate JSON record key",x=>x.transform(raw=>{
    const needle=marker+"_PUBLIC {",p=raw.lastIndexOf(needle);
    return raw.slice(0,p)+raw.slice(p).replace(needle,needle+'"name":"duplicate",');
  }));
  reject("malformed record JSON",x=>x.transform(raw=>{
    const p=raw.lastIndexOf(marker+"_TOTAL "),end=raw.indexOf("\n",p);
    return raw.slice(0,end-1)+raw.slice(end);
  }));
  const privateRecord=f=>f.records.find(r=>r.kind==="AXIOMS"&&r.value.name===privateActualName(37));
  reject("authored private omitted with summaries repaired",({f})=>{
    const p=f.records.indexOf(privateRecord(f));f.records.splice(p,1);
    const o=f.records.find(r=>r.kind==="ORIGIN"&&r.value.module===authoredPrivate.owner).value;
    const t=f.records.find(r=>r.kind==="TOTAL").value;
    o.declarations--;o.private--;t.declarations--;t.private--;
  });
  reject("ambiguous private logical identity with summaries repaired",({f})=>{
    const p=clone(privateRecord(f));p.value.name=privateActualName(19);
    f.records.splice(f.records.length-1,0,p);
    const o=f.records.find(r=>r.kind==="ORIGIN"&&r.value.module===authoredPrivate.owner).value;
    const t=f.records.find(r=>r.kind==="TOTAL").value;
    o.declarations++;o.private++;t.declarations++;t.private++;
  });
  reject("authored private wrong kind",({f})=>{privateRecord(f).value.kind="definition";});
  reject("authored private visibility lost",({f})=>{privateRecord(f).value.private=false;});
  reject("authored private wrong owner",({f})=>{privateRecord(f).value.module=owners[0];});
  reject("authored private missing namespace",({f})=>{
    privateRecord(f).value.name="_private."+authoredPrivate.owner+".37."+authoredPrivate.short_name;
  });
  reject("authored private nonnumeric index",({f})=>{privateRecord(f).value.name=privateActualName("x");});
  reject("authored private noncanonical index",({f})=>{privateRecord(f).value.name=privateActualName("037");});
  reject("authored private wrong optional user tag",({f})=>{privateRecord(f).value.user_name="different";});
  reject("authored private source requirement omitted",({iv})=>{iv.explicit_private_declarations=[];});
  reject("authored private source owner changed",({iv})=>{iv.explicit_private_declarations[0].owner=owners[0];});
  reject("authored private source kind changed",({iv})=>{iv.explicit_private_declarations[0].kind="definition";});
  reject("authored private source name changed",({iv})=>{iv.explicit_private_declarations[0].short_name="different";});
  reject("authored private source declaration changed",({iv})=>{iv.explicit_private_declarations[0].source_declaration="theorem different : True";});
  return {schema:"independent-geometry35-validator-fixtures-v1",status:"PASS",
    fixtures_are_synthetic:true,expected_raw_acceptance:false,
    accepted:result.filter(r=>r.actual==="PASS").length,rejected:result.filter(r=>r.actual==="REJECT").length,
    exact_uint64:{maximum:good.groups.PUBLIC[0].type_fingerprint,
      above_javascript_safe_integer:good.material_contracts[0].body_fingerprint},
    positive_counts:good.counts,cases:result};
}
