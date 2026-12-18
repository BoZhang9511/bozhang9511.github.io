"use strict";
(() => {
const $=id=>document.getElementById(id);
const E=BridgeEngine, C=BridgeCatalog;
let key="", model=null, kind="", mode="encode", lastProof="", lastSolution="", notice;
const norm=t=>t.trim().replace(/\s+/g," ");
const aliases={"flt":"flt-expanded","fermatlasttheorem":"flt","fermat's last theorem":"flt-expanded","fermat’s last theorem":"flt-expanded","fermats last theorem":"flt-expanded","abc":"abc","abc conjecture":"abc","abcconjecture":"abc","flt3":"flt3","flt4":"flt4"};
function match(s) {
  const q=norm(s);
  return Object.hasOwn(aliases,q.toLowerCase())?aliases[q.toLowerCase()]:Object.keys(C).find(k=>norm(C[k].goal)===q)||"";
}
const el=(tag,text,cls="")=>{const n=document.createElement(tag);n.textContent=text;n.className=cls;return n;};
function notify(s) {clearTimeout(notice);$("toast").textContent=s;$("toast").hidden=false;notice=setTimeout(()=>$("toast").hidden=true,2300);}
function save(filename,data,type="text/plain"){
  const url=URL.createObjectURL(new Blob([data],{type:type+";charset=utf-8"}));
  const a=document.createElement("a");a.href=url;a.download=filename;document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),60000);
}
function active(k) {
  key=k;
  for (const b of document.querySelectorAll(".examples [data-key]")) b.setAttribute("aria-pressed",String(b.dataset.key===k || (k==="flt"&&b.dataset.key==="flt-expanded")));
}
function resize(t){t.style.height="auto";t.style.height=Math.min(325,t.scrollHeight+4)+"px";}
function reset(){
  active("");model=null;lastProof="";lastSolution="";kind="";
  $("resultTitle").textContent="Polynomial system";
  $("board").className="board";$("board").replaceChildren();$("stats").replaceChildren();
  $("download").hidden=true;$("converter").hidden=true;$("explorer").hidden=true;
  $("boardCopy").disabled=false;$("status").textContent="";
  $("compile").querySelector("span").textContent="Compile system";
}
function pending(){
  reset();$("board").append(el("p","Compile the proposition to see its equations."));$("boardCopy").disabled=true;
}
function pick(k) {
  $("goal").value=C[k].goal;resize($("goal"));compile();
  try {history.replaceState(null,"","#"+k);} catch {}
}
function chip(title,callback){const b=el("button",title,"chip");b.onclick=callback;return b;}
function stats(...values){$("stats").replaceChildren(...values.map(t=>el("span",t)));}
function buttonFor(k,text){return chip(text,()=>{pick(k);$("result").scrollIntoView({block:"nearest"});});}
function addExplore(k) {
  const panel=$("explorer");panel.hidden=false;panel.replaceChildren();
  const actions=el("div","","line");
  if(k==="abc"){
    panel.append(el("h2","Explore an abc triple"),el("p","Enter coprime positive integers up to 1,000,000. The radical multiplies the distinct primes dividing abc, with c = a + b."));
    for(const [name,value] of [["a",1],["b",8]]){
      const label=el("label",name,"caption");label.style.display="block";
      const n=document.createElement("input");n.id="num"+name;n.inputMode="numeric";n.value=value;n.maxLength=7;
      label.append(n);actions.append(label);
    }
    const out=el("output","");out.setAttribute("aria-live","polite");
    function radical(){
      const [a,b]=["a","b"].map(n=>/^\d{1,7}$/.test($("num"+n).value)?Number($("num"+n).value):0);
      if(a<1||b<1||a>1e6||b>1e6){out.textContent="Enter two integers between 1 and 1,000,000.";return;}
      let x=a,y=b;while(y)[x,y]=[y,x%y];
      if(x!==1){out.textContent="The greatest common divisor is "+x+". Choose coprime inputs.";return;}
      const p=new Set();for(let n of [a,b,a+b]){
        for(let i=2;i*i<=n;++i) if(n%i===0){p.add(i);while(n%i===0)n/=i;}
        if(n>1)p.add(n);
      }
      const primes=[...p].sort((x,y)=>x-y);
      const r=primes.reduce((v,u)=>v*BigInt(u),1n);
      out.textContent=a+" + "+b+" = "+(a+b)+"  ·  rad(abc) = "+primes.join(" × ")+" = "+r;
    }
    const calc=el("button","Calculate","primary");calc.onclick=radical;
    actions.append(calc,buttonFor("abc-example","Proof for 1 + 8 = 9"));panel.append(actions,out);radical();
    for (const n of actions.querySelectorAll("input")) n.oninput=radical;
  } else {
    panel.append(el("h2","Explore Fermat’s Last Theorem"),el("p","View a checked proof for an individual exponent, or inspect equations for the existence of a counterexample. A solution of that system would contradict FLT."));
    actions.append(buttonFor("flt3","Exponent 3"),buttonFor("flt4","Exponent 4"),buttonFor(k==="ce"?"flt-expanded":"ce",k==="ce"?"Full statement":"Counterexample system"));
    panel.append(actions);
  }
}
function statement(k) {
  kind="statement";const isABC=k==="abc";
  $("resultTitle").textContent=isABC?"abc conjecture":"Fermat’s Last Theorem";
  const m=el("div","","math");
  m.innerHTML=isABC?"<i>c</i> ≤ <i>K</i> · rad(<i>abc</i>)<sup>1+ε</sup>":"<i>a</i><sup>n</sup> + <i>b</i><sup>n</sup> ≠ <i>c</i><sup>n</sup> &nbsp; (<i>n</i> ≥ 3)";
  $("board").append(m,el("p","Lean accepted the statement. No proof or proof-equivalent polynomial system is included for the full "+(isABC?"conjecture.":"theorem.")));
  stats("Statement only","Lean 4.24","Mathlib");
  $("status").textContent="Checked before publication";
  $("download").hidden=false;$("download").querySelector("span").textContent=".lean";
  $("compile").querySelector("span").textContent="Inspect statement";
  addExplore(k);
}
function hydrate(item) {
  const s=item.system;
  const coeff=x=>typeof x==="object"?(x.$hex.startsWith("-")?-BigInt(x.$hex.slice(1)):BigInt(x.$hex)):BigInt(x);
  return {names:item.proof?["z"]:["a","b","c","n"],variables:s.variables,rows:s.rows.map(row=>row.map(([v,...indices])=>[coeff(v),...indices]))};
}
function renderRows(){
  const board=$("board");const names=model.names.slice();
  const used=new Set(names);
  for(let j=0;names.length<model.variables;j++){
    const name=kind==="counter"?"v"+(j+1):j<6?["u","v","w","s","t","r"][j]:"v"+j;
    if(!used.has(name)){names.push(name);used.add(name);}
  }
  const degree=model.rows.reduce((d,row)=>row.reduce((d,t)=>Math.max(t.length-1,d),d),0);
  if(!model.rows.length)board.append(el("div","0 = 0","math"),el("p","The identity holds for every natural assignment."));
  if(model.rows.length>3)board.classList.add("long");
  const frag=document.createDocumentFragment();
  for(const row of model.rows.slice(0,100)){
    const line=el("div","","math");
    for(let side of [1n,-1n]){
      let seen=false;
      for(const [c,...ids] of row) {
        const magnitude=c*side;if(magnitude<=0n)continue;
        if(seen)line.append(" + ");seen=true;
        if(!ids.length||magnitude!==1n)line.append(String(magnitude)+(ids.length?" · ":""));
        if(ids.length)line.append(el("i",names[ids[0]]));
        if(ids.length===2){
          if(ids[0]===ids[1])line.append(el("sup","2"));
          else line.append(" · ",el("i",names[ids[1]]));
        }
      }
      if(!seen)line.append("0");
      if(side===1n)line.append(" = ");
    }
    if(line.textContent.length>31)line.classList.add("smallcode");
    frag.append(line);
  }
  if(model.rows.length>100)frag.append(el("p","First 100 rows shown. Download JSON for all equations."));
  board.append(frag);
  stats(model.variables+" variable"+(model.variables===1?"":"s"), model.rows.length+" equation"+(model.rows.length===1?"":"s"),"Degree "+degree);
  $("status").textContent=kind==="certificate"?"Checked proof code":kind==="counter"?"Negation of FLT only":"Natural numbers · ℕ";
  $("download").hidden=false;$("download").querySelector("span").textContent="JSON";
  if(kind==="counter"){
    $("resultTitle").textContent="Counterexample system";addExplore("ce");
  }
}
function emptyResult(){
  $("output").textContent="";$("feedback").replaceChildren();$("feedback").className="";
}
function switchMode(next){
  mode=next;const encode=mode==="encode";
  $("encode").setAttribute("aria-pressed",String(encode));$("decode").setAttribute("aria-pressed",String(!encode));
  $("inputLabel").textContent=encode?(kind==="certificate"?"Stored proof":"Lean tuple or witnesses"):"Full assignment";
  $("outputLabel").textContent=encode?"Natural-number solution":"Lean proof term";
  $("convert").textContent=encode?"Encode proof":"Decode solution";
  $("input").placeholder=encode?"⟨3, 4, by decide⟩ or [3, 4]":"Enter every coordinate in order";
  $("input").value=encode?lastProof:lastSolution;
  emptyResult();resize($("input"));
  if($("input").value)convert();
}
function convert(){
  emptyResult();const source=$("input").value.trim();
  try{
    let xs,proof;
    if(mode==="encode"){
      if(kind==="certificate"){
        if(source!==C[key].proof)throw Error("Use the exact checked proof in this example. Open in Lean to try a different proof.");
        const bytes=new TextEncoder().encode(source);
        let code=1n;
        for(const b of bytes)code=(code<<8n)+BigInt(b);
        xs=[code];
        if(!E.verify(model,xs))throw Error("Proof code mismatch.");
      }else xs=E.encode(model,source);
      proof=source;lastProof=proof;
    }else{
      if(!source)throw Error("Enter the complete assignment.");
      xs=E.parseList(source);
      if(!E.verify(model,xs))throw Error("Enter "+model.variables+" natural coordinates that satisfy every equation.");
      proof=kind==="certificate"?C[key].proof:E.decode(model,xs);
      lastProof=proof;
    }
    lastSolution=E.formatList(xs);
    $("output").textContent=mode==="encode"?lastSolution:proof;
    $("feedback").innerHTML='<svg><use href="#ok"/></svg>';
    $("feedback").append(model.rows.length===1?"The equation holds":model.rows.length?"All "+model.rows.length+" equations hold":"Identity holds");
  }catch(e){
    $("feedback").className="bad";$("feedback").textContent=e.message;
    if(mode==="encode")lastSolution="";else lastProof="";
  }
}
function compile(){
  reset();const source=$("goal").value.trim(), k=match(source);
  active(k);
  if(k){
    $("goal").value=C[k].goal;resize($("goal"));
    if(!C[k].proof&&k!=="ce"){statement(k);return;}
  }
  try{
    if(k&&C[k].system){kind=k==="ce"?"counter":"certificate";model=hydrate(C[k]);}
    else{kind="arithmetic";model=E.compile($("goal").value);}
    renderRows();
    if(kind!=="counter"){
      $("converter").hidden=false;
      $("scope").textContent=kind==="certificate"?"The equation stores the UTF-8 code of this proof, checked in Lean 4.24 before publication. It accepts only that proof.":"The browser checks the numbers in your tuple. Use Open in Lean to check the proof itself.";
      lastProof=k?C[k].proof:"";
      switchMode("encode");
    }
  }catch(e){
    $("resultTitle").textContent="No system generated";$("board").className="board error";
    $("board").replaceChildren(el("div",e.message),el("p","Try Open in Lean for other Mathlib statements."));
    $("boardCopy").disabled=true;$("status").textContent="No conclusion about provability";
  }
}
function leanCode(){
  let goal=$("goal").value.trim(); const k=match(goal);
  if(k)goal=C[k].goal;
  if(!goal)return "";
  let proof="";
  if(kind==="certificate"||kind==="arithmetic"){
    const text=$("input").value.trim();
    if(mode==="decode")proof=$("output").textContent;
    else if(text && !/^[\d[(]/.test(text))proof=text;
    else if(lastSolution&&$("output").textContent)proof=E.decode(model,E.parseList(lastSolution));
  }
  let file="import Mathlib\n\n";
  if(proof)file+="example : (\n"+goal+"\n) :=\n"+proof.split("\n").map(line=>"  "+line).join("\n")+"\n";
  else file+="#check ((\n"+goal+"\n) : Prop)\n";
  if(k==="ce")file+="\nexample : (¬ FermatLastTheorem) ↔ (\n"+goal+"\n) := "+C.ce.equivalence+"\n";
  return file;
}
function saveLean(){const code=leanCode();if(!code)return notify("Enter a proposition first.");save((key||"Proposition")+".lean",code);}
$("saveCode").onclick=saveLean;
$("lean").onclick=()=>{
  const code=leanCode();if(!code)return notify("Enter a proposition first.");
  if(code.length>12000)return notify("Use Save Lean file for long inputs.");
  window.open("https://live.lean-lang.org/#project=mathlib-stable&code="+encodeURIComponent(code),"_blank","noopener,noreferrer");
};
$("download").onclick=()=>{
  if(model){
    const data=JSON.parse(E.stringify(model));
    const obj={mode:kind,goal:$("goal").value,system:data,binders:model.names};
    if(kind==="counter")obj.relation="counterexample to FermatLastTheorem, not a proof";
    if(kind==="certificate")obj.proofs=[C[key].proof];
    save((key||"system")+".json",JSON.stringify(obj),"application/json");
  }else saveLean();
};
for(const b of document.querySelectorAll("[data-copy]")){
  b.onclick=async()=>{
    const id=b.dataset.copy;
    const text=id==="board"?(model?E.stringify(model):$("goal").value):$(id).value||$(id).textContent;
    if(!text)return notify("Nothing to copy yet.");
    try{await navigator.clipboard.writeText(text);notify(id==="board"&&model?"System JSON copied":"Copied");}
    catch{dialog("Copy text");const area=el("textarea",text);$("body").append(area);area.focus();area.select();}
  };
}
function dialog(title){
  $("modalTitle").textContent=title;$("body").replaceChildren();$("modal").showModal();
}
$("close").onclick=()=>$("modal").close();
$("help").onclick=()=>{
  dialog("Using LeanBridge");
  for(const [title,p] of [
    ["Compile","Type an existential statement over ℕ using +, *, literal powers, comparisons, ∧ and ∨. The local compiler produces equations with natural-number variables."],
    ["Encode and decode","Enter witnesses in binder order or paste a Lean tuple. Decode uses the entire solution, including auxiliary values. The browser checks arithmetic without running Lean tactics."],
    ["FLT and abc","Type FLT or abc to load a statement checked in Mathlib. The full statements have no proof system here. The FLT counterexample equations have the opposite logical direction."],
    ["Lean files","Open in Lean sends your current code to the external Lean editor with Mathlib. Its version may differ from the checked examples. Save Lean file keeps a local copy."],
    ["iPhone and iPad","In Safari, tap Share and choose Add to Home Screen. After the first online visit, the local tools can work offline. The external Lean editor needs internet access."]
  ])$("body").append(el("h3",title),el("p",p));
};
$("more").onclick=()=>{
  dialog("Choose an example");
  for(const [k,item] of Object.entries(C)){
    const b=el("button",item.title,"pick");
    b.append(el("span",item.arithmetic?"Direct arithmetic":k==="ce"?"System for the negation":item.proof?"Checked certificate":"Statement only"));
    b.onclick=()=>{$("modal").close();pick(k);};
    $("body").append(b);
  }
};
for(const b of document.querySelectorAll(".examples [data-key]")) b.onclick=()=>pick(b.dataset.key);
let focus=$("goal");
for(const t of [$("goal"),$("input")])t.onfocus=()=>focus=t;
for(const symbol of ["∃","∀","ℕ","ℝ","≤","≠","∧","∨","⟨","⟩"]){
  const b=el("button",symbol);
  b.onmousedown=e=>e.preventDefault();
  b.onclick=()=>{
    const t=$("converter").hidden?$("goal"):focus;
    t.focus();t.setRangeText(symbol,t.selectionStart,t.selectionEnd,"end");t.dispatchEvent(new Event("input"));
  };
  $("keys").append(b);
}
$("encode").onclick=()=>{if(mode!=="encode")switchMode("encode");};
$("decode").onclick=()=>{if(mode!=="decode")switchMode("decode");};
$("input").oninput=()=>{emptyResult();resize($("input"));if(mode==="encode"){lastProof=$("input").value;lastSolution="";}else{lastSolution=$("input").value;lastProof="";}};
$("goal").oninput=()=>{pending();resize($("goal"));};
$("clear").onclick=()=>{$("goal").value="";pending();$("goal").focus();resize($("goal"));};
$("convert").onclick=convert;
$("compile").onclick=()=>{compile();$("result").scrollIntoView({block:"nearest"});};
document.addEventListener("keydown",e=>{if(e.key==="Enter"&&(e.ctrlKey||e.metaKey)){e.preventDefault();if(e.target===$("input"))convert();else compile();}});
const initial=location.hash.slice(1);pick(Object.hasOwn(C,initial)?initial:"triangle");
if(location.protocol==="https:"&&"serviceWorker" in navigator) navigator.serviceWorker.register("./sw.js",{scope:"./"}).catch(()=>{});
})();
