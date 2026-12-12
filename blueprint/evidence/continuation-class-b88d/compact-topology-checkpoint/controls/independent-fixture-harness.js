function exerciseCompactTopology15Validator(validate, inventory) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const marker="CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D";
  const owners=inventory.owners.map(m=>m.module);
  const hashSource = (function () {
  const utf8Bytes = function utf8Bytes(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<0x80?1:c<0x800?2:c<0x10000?3:4;}const b=new Uint8Array(n);let i=0;for(const ch of s){const c=ch.codePointAt(0);if(c<0x80)b[i++]=c;else if(c<0x800){b[i++]=0xc0|(c>>>6);b[i++]=0x80|(c&63);}else if(c<0x10000){b[i++]=0xe0|(c>>>12);b[i++]=0x80|((c>>>6)&63);b[i++]=0x80|(c&63);}else{b[i++]=0xf0|(c>>>18);b[i++]=0x80|((c>>>12)&63);b[i++]=0x80|((c>>>6)&63);b[i++]=0x80|(c&63);}}return b;};
  const sha256BytesHex = function sha256BytesHex(bytes) {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const n=bytes.length,len=Math.ceil((n+9)/64)*64,b=new Uint8Array(len); b.set(bytes); b[n]=0x80;
  const bitHi=Math.floor(n*8/4294967296),bitLo=(n*8)>>>0;
  for(let i=0;i<4;i++){b[len-8+i]=(bitHi>>>(24-8*i))&255;b[len-4+i]=(bitLo>>>(24-8*i))&255;}
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],W=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<len;off+=64){
    for(let i=0;i<16;i++){const j=off+4*i;W[i]=((b[j]<<24)|(b[j+1]<<16)|(b[j+2]<<8)|b[j+3])>>>0;}
    for(let i=16;i<64;i++){const s0=ror(W[i-15],7)^ror(W[i-15],18)^(W[i-15]>>>3),s1=ror(W[i-2],17)^ror(W[i-2],19)^(W[i-2]>>>10);W[i]=(W[i-16]+s0+W[i-7]+s1)>>>0;}
    let [a,b0,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const S1=ror(e,6)^ror(e,11)^ror(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+W[i])>>>0;
      const S0=ror(a,2)^ror(a,13)^ror(a,22),maj=(a&b0)^(a&c)^(b0&c),t2=(S0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b0;b0=a;a=(t1+t2)>>>0;
    }
    const v=[a,b0,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
};
  return function sha256Utf8(text) { return sha256BytesHex(utf8Bytes(text)); };
})();
  const audit="JainFirst.Unconditional.ContinuationLevelClass.ConservationCompactTopologyB88dAudit";
  const commit="f".repeat(40),repo="/repo",run=repo+"/.lean-ci/runs/fixture";
  const checks=Object.fromEntries(inventory.owners.map(m=>[m.module,{blob_sha:m.blob_sha,sha256:hashSource(m.full_source),source_commit:commit}]));
  checks[audit]={blob_sha:"a".repeat(40),sha256:"b".repeat(64),source_commit:commit};
  const sourcePublic=inventory.owners.flatMap(m=>m.public_declarations.map(d=>({...d,owner:m.module})));
  const pubs=sourcePublic.map((r,i)=>({name:r.name,module:r.owner,
    kind:r.expected_lean_kind==="defnInfo"?"definition":"theorem",level_parameters:i%3?[]:["u"],
    type:r.source_header,type_fingerprint:(18446744073709551615n-BigInt(i)).toString()}));
  const ax=pubs.map(r=>({...r,private:false,exported:true,required_public:true,
    axioms:["propext","Classical.choice","Quot.sound"]}));
  const sourcePrivate=inventory.owners.flatMap(m=>m.private_declarations.map(d=>({...d,owner:m.module})));
  const actualPrivateName=(owner,user)=>"_private."+owner+".37."+user;
  for(let i=0;i<sourcePrivate.length;i++){
    const r=sourcePrivate[i];
    ax.push({name:actualPrivateName(r.owner,r.name),module:r.owner,
      kind:r.expected_lean_kind==="defnInfo"?"definition":"theorem",type:r.source_header,
      type_fingerprint:String(i+123),private:true,exported:false,required_public:false,
      axioms:i%2?[]:["propext"]});
  }
  ax.push({name:"_private."+owners[0]+".0.affineFootprint.eq_1",module:owners[0],kind:"theorem",
    type:"True",type_fingerprint:"99",private:true,exported:true,required_public:false,axioms:[]});
  ax.push({name:owners[1]+".match_1",module:owners[1],kind:"definition",type:"Prop → Prop",
    type_fingerprint:"100",private:false,exported:true,required_public:false,axioms:["Classical.choice"]});
  const contracts=inventory.material_body_obligations.map((r,i)=>{
    const name=r.must_be_private?actualPrivateName(r.owner,r.user_name):r.user_name;
    const a=ax.find(x=>x.name===name);
    return {name,module:r.owner,user_name:r.user_name,private:r.must_be_private,
      material_kind:r.must_be_private?"named_private":"public",
      ...(r.must_be_private?{source_name:r.user_name}:{}),
      type_fingerprint:a.type_fingerprint,
      body:r.full_source_declaration,body_fingerprint:(9007199254740993n+BigInt(i)).toString()};
  });
  const summary=rs=>({declarations:rs.length,private:rs.filter(x=>x.private).length,
    exported:rs.filter(x=>x.exported).length,required_public:rs.filter(x=>x.required_public).length,
    required_theorems:rs.filter(x=>x.required_public&&x.kind==="theorem").length,
    required_definitions:rs.filter(x=>x.required_public&&x.kind==="definition").length,
    required_inductives:0,distinct_axioms:[...new Set(rs.flatMap(x=>x.axioms))]});
  const records=[];
  for(const p of pubs){records.push({kind:"PUBLIC",value:p});const c=contracts.find(x=>x.name===p.name);
    if(c)records.push({kind:"CONTRACT",value:c});}
  records.push(...contracts.filter(c=>c.private).map(value=>({kind:"CONTRACT",value})));
  for(const o of owners){const rows=ax.filter(a=>a.module===o);
    records.push(...rows.map(value=>({kind:"AXIOMS",value})),{kind:"ORIGIN",value:{module:o,...summary(rows)}});}
  records.push({kind:"TOTAL",value:{modules:15,...summary(ax),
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
  const good=attempt("complete 15-owner fixture",true,()=>validate(base,inventory,checks,"success",commit));
  if(good.groups.PUBLIC[0].type_fingerprint!=="18446744073709551615" ||
      good.material_contracts[0].body_fingerprint!=="9007199254740993")
    throw Error("Exact UInt64 token was rounded");
  attempt("BOM and timestamp-prefixed raw",true,()=>validate("\uFEFF"+base.replace(/^\uFEFF/,"")
    .split("\n").map(x=>"2026-12-11T00:00:00.0000000Z "+x).join("\n"),inventory,checks,"success",commit));
  attempt("info-prefixed fresh audit rows",true,()=>validate(base.replaceAll("\n"+marker,
    "\ninfo: "+path(audit)+":99:0: "+marker),inventory,checks,"success",commit));
  const canonical=clone(inventory);
  canonical.required_public.forEach(r=>{r.kind=r.kind==="defnInfo"?"definition":"theorem";});
  canonical.owners.forEach(m=>[...m.public_declarations,...m.private_declarations].forEach(r=>{
    r.expected_lean_kind=r.expected_lean_kind==="defnInfo"?"definition":"theorem";}));
  canonical.material_body_obligations.forEach(r=>{r.expected_lean_kind="definition";});
  canonical.private_named_type_obligations.forEach(r=>{r.kind=r.kind==="defnInfo"?"definition":"theorem";});
  attempt("normalized definition inventory",true,()=>validate(base,canonical,checks,"success",commit));
  const exportedPrivate=clone(original);
  const pa=exportedPrivate.records.find(r=>r.kind==="AXIOMS"&&r.value.private&&r.value.kind==="definition").value;
  pa.exported=true;
  exportedPrivate.records.find(r=>r.kind==="ORIGIN"&&r.value.module===pa.module).value.exported++;
  exportedPrivate.records.find(r=>r.kind==="TOTAL").value.exported++;
  exportedPrivate.records.find(r=>r.kind==="CONTRACT"&&r.value.name===pa.name).value.exported=true;
  attempt("private material may also be exported",true,()=>validate(render(exportedPrivate),inventory,checks,"success",commit));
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
  reject("audit before owner compiles",({f})=>{[f.commands[0],f.commands[15]]=[f.commands[15],f.commands[0]];});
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
  reject("wrong public kind",({f})=>{first(f,"PUBLIC").kind="theorem";});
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
  reject("substituted material name",({f})=>{first(f,"CONTRACT").name=pubs.at(-1).name;});
  reject("wrong material owner",({f})=>{first(f,"CONTRACT").module=owners.at(-1);});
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
  reject("wrong total modules",({f})=>{first(f,"TOTAL").modules=14;});
  reject("wrong total declarations",({f})=>{first(f,"TOTAL").declarations++;});
  reject("wrong total definitions",({f})=>{first(f,"TOTAL").required_definitions=0;});
  reject("wrong total axiom union",({f})=>{first(f,"TOTAL").distinct_axioms=[];});
  reject("weakened allowed axiom set",({f})=>{first(f,"TOTAL").allowed_axioms.push("sorryAx");});
  reject("incomplete source check inventory",({sc})=>{delete sc[owners[0]];});
  reject("changed executed source blob",({sc})=>{sc[owners[0]].blob_sha="e".repeat(40);});
  reject("changed executed source hash",({sc})=>{sc[owners[0]].sha256="e".repeat(64);});
  reject("wrong executed source-check commit",({sc})=>{sc[owners[0]].source_commit="e".repeat(40);});
  reject("wrong source owner count",({iv})=>{iv.owners.pop();});
  reject("wrong source public count",({iv})=>{iv.required_public.pop();});
  reject("omitted source material contract",({iv})=>{iv.material_body_obligations.pop();});
  reject("substituted source material contract",({iv})=>{iv.material_body_obligations[0].user_name=pubs.at(-1).name;});
  reject("owner public source list differs",({iv})=>{iv.owners[0].public_declarations=[];});
  reject("duplicate JSON record key",x=>x.transform(raw=>{
    const needle=marker+"_PUBLIC {",p=raw.lastIndexOf(needle);
    return raw.slice(0,p)+raw.slice(p).replace(needle,needle+'"name":"duplicate",');
  }));
  reject("malformed record JSON",x=>x.transform(raw=>{
    const p=raw.lastIndexOf(marker+"_TOTAL "),end=raw.indexOf("\n",p);
    return raw.slice(0,end-1)+raw.slice(end);
  }));
  reject("missing private material body",({f})=>{
    f.records.splice(f.records.findIndex(r=>r.kind==="CONTRACT"&&r.value.private),1);});
  reject("private material replaced by public name",({f})=>{
    f.records.find(r=>r.kind==="CONTRACT"&&r.value.private).value.name=pubs[0].name;});
  reject("private material visibility mismatch",({f})=>{
    f.records.find(r=>r.kind==="CONTRACT"&&r.value.private).value.private=false;});
  reject("private material user name mismatch",({f})=>{
    f.records.find(r=>r.kind==="CONTRACT"&&r.value.private).value.user_name+=".wrong";});
  reject("private definition body truncated",({f})=>{
    f.records.find(r=>r.kind==="CONTRACT"&&r.value.private).value.body="⋯";});
  reject("authored private type omitted despite adjusted summaries",({f})=>{
    const index=f.records.findIndex(r=>r.kind==="AXIOMS"&&r.value.private&&!r.value.exported);
    const a=f.records[index].value;f.records.splice(index,1);
    const o=f.records.find(r=>r.kind==="ORIGIN"&&r.value.module===a.module).value;
    o.declarations--;o.private--;first(f,"TOTAL").declarations--;first(f,"TOTAL").private--;
  });
  reject("ambiguous authored private name",({f})=>{
    const a=clone(f.records.find(r=>r.kind==="AXIOMS"&&r.value.private&&!r.value.exported));
    a.value.name=a.value.name.replace(".37.",".38.");
    f.records.splice(f.records.length-1,0,a);
  });
  reject("wrong authored private kind",({f})=>{
    f.records.find(r=>r.kind==="AXIOMS"&&r.value.private&&!r.value.exported).value.kind="definition";
  });
  reject("wrong private user-name tag",({f})=>{
    f.records.find(r=>r.kind==="AXIOMS"&&r.value.private&&!r.value.exported).value.user_name="different";
  });
  reject("authored private owner mismatch",({f})=>{
    f.records.find(r=>r.kind==="AXIOMS"&&r.value.private&&!r.value.exported).value.module=owners[14];
  });
  reject("private source type inventory omitted",({iv})=>{iv.private_named_type_obligations.pop();});
  reject("generated state obligation inserted",({iv})=>{iv.generated_state_obligations.push({name:"wrong"});});
  reject("private material obligation omitted",({iv})=>{
    iv.material_body_obligations=iv.material_body_obligations.filter(r=>!r.must_be_private);});
  reject("private material source body substituted",({iv})=>{
    iv.material_body_obligations.find(r=>r.must_be_private).material_definition_body="False";
  });
  reject("embedded source bytes changed",({iv})=>{
    iv.owners[0].full_source+="\n";iv.owners[0].source_character_count++;
  });
  reject("missing material type fingerprint",({f})=>{delete first(f,"CONTRACT").type_fingerprint;});
  reject("wrong material type fingerprint",({f})=>{first(f,"CONTRACT").type_fingerprint="0";});
  reject("missing material category",({f})=>{delete first(f,"CONTRACT").material_kind;});
  reject("wrong material category",({f})=>{first(f,"CONTRACT").material_kind="named_private";});
  reject("missing material private flag",({f})=>{delete first(f,"CONTRACT").private;});
  reject("missing private logical source name",({f})=>{
    delete f.records.find(r=>r.kind==="CONTRACT"&&r.value.private).value.source_name;
  });
  reject("wrong private logical source name",({f})=>{
    f.records.find(r=>r.kind==="CONTRACT"&&r.value.private).value.source_name="different";
  });
  return {schema:"independent-topology15-validator-fixtures-v1",status:"PASS",
    fixtures_are_synthetic:true,expected_raw_acceptance:false,
    accepted:result.filter(r=>r.actual==="PASS").length,rejected:result.filter(r=>r.actual==="REJECT").length,
    exact_uint64:{maximum:good.groups.PUBLIC[0].type_fingerprint,
      above_javascript_safe_integer:good.material_contracts[0].body_fingerprint},
    positive_counts:good.counts,cases:result};
}
