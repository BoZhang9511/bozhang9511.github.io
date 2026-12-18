// Exercise the actual event handlers in a small DOM fixture.
const {test} = require('node:test'), a = require('node:assert/strict');
const fs = require('node:fs');
const web = fs.existsSync(__dirname+'/../docs/index.html') ? '../docs/' : '../../';
const html = fs.readFileSync(__dirname+'/'+web+'index.html', 'utf8');
const nodes = Object.create(null);
class Element {
  constructor(tag){this.tag=tag;this.style={};this.data={};this.dataset={};this.children=[];this.value="";this.scrollHeight=90;this.classList={add(){}};}
  set id(x){nodes[x]=this;}
  set textContent(x){this.children=[x];}
  get textContent(){return this.children.map(t=>typeof t==='object'?t.textContent:t).join('');}
  set innerHTML(x){this.children=[x];}
  append(...items){this.children.push(...items);}
  replaceChildren(...items){this.children=items;}
  querySelector(){return this.s??=new Element('span');}
  querySelectorAll(tag){return this.children.filter(x=>typeof x==='object').flatMap(x=>[...(x.tag===tag?[x]:[]),...x.querySelectorAll(tag)]);}
  setAttribute(k,v){this.data[k]=v;}
  scrollIntoView(){} showModal(){} close(){} focus(){}
}
for(const [,tag,id] of html.matchAll(/<(\w+) [^>]*\bid="([^"]+)"/g))new Element(tag).id=id;
globalThis.location={hash:"",protocol:"file:"};
globalThis.document={createDocumentFragment:()=>new Element("fragment"),getElementById:id=>nodes[id],createElement:tag=>new Element(tag),querySelectorAll:()=>[],addEventListener(){}};
globalThis.history={replaceState(){}};
globalThis.window={open(t){this.opened=t;}};
for(const path of ['engine','catalog','app'])require(web+path+'.js');
function load(text){nodes.goal.value=text;nodes.goal.oninput();nodes.compile.onclick();}
test('start and convert, reject a modified solution',()=>{
  a.equal(nodes.output.textContent,'[3, 4, 2, 0]');
  nodes.decode.onclick();a.equal(nodes.output.textContent,"⟨3, 4, by decide⟩");
  nodes.input.value="[3,4,1,1]";nodes.input.oninput();nodes.convert.onclick();
  a.equal(nodes.feedback.className,'bad');
  load('∃ n : ℕ, n * n = 9');nodes.input.value='[3]';nodes.input.oninput();nodes.convert.onclick();
  a.equal(nodes.output.textContent,'[3]');
});
test('FLT and abc have no claimed proof, show concrete separate cases',()=>{
  load('FLT');a.equal(nodes.converter.hidden,true);a.match(nodes.goal.value,/∀ n/);
  nodes.explorer.querySelectorAll('button')[2].onclick();a.match(nodes.status.textContent,/Negation/);
  a.match(nodes.stats.textContent,/85 equations/);
  load("ABC");a.equal(nodes.converter.hidden,true);a.match(nodes.explorer.textContent,/2 × 3 = 6/);
  nodes.numb.value="12";nodes.numa.value="3";nodes.numa.oninput();
  a.match(nodes.explorer.textContent,/common divisor is 3/);
});
test("every preset exports Lean, turns checked certificates back into terms",()=>{
  for(const [k,item] of Object.entries(BridgeCatalog)){
    load(item.goal);
    nodes.lean.onclick();
    const code=decodeURIComponent(window.opened.split("code=")[1]);
    a.ok(code.includes(item.goal),k);
    if(process.env.LEANBRIDGE_EXPORTS){
      fs.appendFileSync(process.env.LEANBRIDGE_EXPORTS, '\n-- '+k+'\n'+code.replace(/^import Mathlib\n/,''));
    }
    if(item.proof){
      a.equal(nodes.converter.hidden,false);
      a.ok(nodes.output.textContent,k);
      nodes.decode.onclick();
      a.equal(nodes.output.textContent,item.proof,k);
    }
  }
  load("∀ n : ℕ, n = n");a.equal(nodes.converter.hidden,true);
  a.equal(nodes.resultTitle.textContent,"No system generated");
});
