import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
const D={e:'#DIV/0!'},V={e:'#VALUE!'},R={e:'#REF!'},M={e:'#NAME?'},A={e:'#N/A'},U={e:'#NUM!'},C={e:'#CIRC!'};
const isE=v=>v?.e!==undefined;
const zv=v=>v===+v?0:typeof v=='string'?'':false;
const toN=v=>{if(v===+v)return v;if(v===null)return 0;if(isE(v))return v;if(typeof v=='boolean')return+v;const m=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/.exec(v);return m?m[2]?+m[1]/100:+m[1]:V};
const toT=v=>typeof v=='string'?v:v==null?'':isE(v)?v:typeof v=='boolean'?(v?'TRUE':'FALSE'):v===0?'0':''+Number(v.toPrecision(15));
const toB=v=>typeof v=='boolean'?v:isE(v)?v:v===null?false:v===+v?v!==0:({TRUE:true,FALSE:false}[v.toUpperCase()]??V);
const rank=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const ord=(a,b)=>{if(a===null)a=zv(b);if(b===null)b=zv(a);const x=rank(a),y=rank(b);if(x!==y)return x<y?-1:1;if(x===1){a=a.toLowerCase();b=b.toLowerCase()}return a<b?-1:a>b?1:0};
const fin=x=>Number.isFinite(x)?x:U;
const wh=v=>isE(v)?v:Math.trunc(v);
const TK=/\s*(?:(\d+(?:\.\d+)?)|("[^"]*")|([A-Z][1-9]\d{0,2}(?::[A-Z][1-9]\d{0,2})?)|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
function parse(s){
  s=s.replace(/\$/g,'');
  const t=[];let m,i=0;TK.lastIndex=0;
  while(TK.lastIndex<s.length&&(m=TK.exec(s)))t.push(m);
  const op=v=>t[i]?.[5]===v;
  const bin=(n,o)=>()=>{let a=n();while(o.includes(t[i]?.[5]))a=['b',t[i++][5],a,n()];return a};
  const prim=()=>{
    const x=t[i++];
    if(x[1])return['l',+x[1]];
    if(x[2])return['l',x[2].slice(1,-1)];
    if(x[3]){const p=x[3].split(':'),a=at(p[0]),b=p[1]?at(p[1]):a;return['g',[a[0],a[1],b[0],b[1]],p[1]!==undefined]}
    if(x[4]){const w=x[4].toUpperCase();if(!op('('))return['l',{TRUE:true,FALSE:false}[w]??M];const a=[];for(i++;!op(')');op(',')&&i++)a.push(cmp());i++;return['f',w,a]}
    const e=cmp();i++;return e;
  };
  const un=()=>op('-')||op('+')?['n',t[i++][5],un()]:prim();
  const pc=()=>{let a=un();for(;op('%');i++)a=['p',a];return a};
  const cmp=bin(bin(bin(bin(bin(pc,'^'),'*/'),'+-'),'&'),['=','<>','<','>','<=','>=']);
  return cmp();
}
function binop(o,a,b){
  if(o==='&'){const s=toT(a);if(isE(s))return s;const t=toT(b);return isE(t)?t:s+t}
  if(!'+-*/^&'.includes(o)){if(isE(a))return a;if(isE(b))return b;const d=ord(a,b);return{'=':d===0,'<>':d!==0,'<':d<0,'>':d>0,'<=':d<=0,'>=':d>=0}[o]}
  const x=toN(a);if(isE(x))return x;const y=toN(b);if(isE(y))return y;
  if(o==='+')return fin(x+y);if(o==='-')return fin(x-y);if(o==='*')return fin(x*y);
  if(o==='/')return y===0?D:fin(x/y);
  if(x===0)return y===0?U:y<0?D:0;const p=x**y;return p!==p?U:fin(p);
}
function workbook(text){
  const cells=new Map(),order=[];
  for(const line of text.split('\n')){
    if(!line)continue;
    const[ref,s]=line.split('\t'),c=ref.charCodeAt(0)-64,r=+ref.slice(1),x={};
    if(s[0]==='='){x.f=1;x.a=parse(s.slice(1));order.push(ref)}
    else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
    cells.set(r*32+c,x);
  }
  const fmt=v=>isE(v)?v.e:typeof v=='string'?JSON.stringify(v):typeof v=='boolean'?(v?'TRUE':'FALSE'):''+v;
  const walk=(n,ds)=>{if(!Array.isArray(n))return;if(n[0]==='g'){const q=n[1];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++){const k=r*32+c,y=cells.get(k);if(y&&y.f)ds.add(k)}}else n.forEach(y=>walk(y,ds))};
  const deps=new Map();
  for(const[k,x]of cells)if(x.f){const ds=new Set();walk(x.a,ds);deps.set(k,[...ds])}
  const circ=new Set(),st=new Map(),sk=[];
  const dfs=k=>{st.set(k,1);sk.push(k);for(const y of deps.get(k)){if(!st.has(y))dfs(y);else if(st.get(y)===1)for(const z of sk.slice(sk.indexOf(y)))circ.add(z)}sk.pop();st.set(k,2)};
  for(const k of deps.keys())if(!st.has(k))dfs(k);
  const get=(c,r)=>{const k=r*32+c,x=cells.get(k);if(!x)return null;if(!x.f)return x.v;if(circ.has(k))return C;if(x.v===undefined)x.v=ev(x.a)??0;return x.v};
  const rect=n=>n[0]==='g'?n[1]:null;
  const cellsOf=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(get(c,r));return o};
  const nums=a=>{const o=[];for(const x of a){const q=rect(x);if(q){for(const v of cellsOf(q)){if(isE(v))return v;if(v===+v)o.push(v)}}else{const v=toN(ev(x));if(isE(v))return v;o.push(v)}}return o};
  const look=(v,l,t)=>{let f=-1;const rv=rank(v);for(let k=0;k<l.length;k++){const x=l[k];if(x===null||isE(x)||rank(x)!==rv)continue;const o=ord(x,v);if(t===0){if(o===0)return k}else if(t>0?o<=0:o>=0)f=k;else break}return f};
  function ev(n){
    const k=n[0];
    if(k==='l')return n[1];
    if(k==='g')return n[2]?V:get(n[1][0],n[1][1]);
    if(k==='n'){const v=ev(n[2]);if(n[1]==='+')return v;const x=toN(v);return isE(x)?x:-x}
    if(k==='p'){const v=toN(ev(n[1]));return isE(v)?v:v/100}
    if(k==='f'){const f=F[n[1]];return f?f(n[2]):M}
    return binop(n[1],ev(n[2]),ev(n[3]));
  }
  function side(a,l){const t=toT(ev(a[0]));if(isE(t))return t;const n=a[1]?wh(toN(ev(a[1]))):1;if(isE(n))return n;if(n<0)return V;return l?t.slice(0,n):n===0?'':t.slice(-n)}
  function part(a,k){let n=toN(ev(a[0]));if(isE(n))return n;n|=0;if(n<61||n>2958465)return U;const d=new Date((n-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k]}
  const F={
    SUM:a=>{const x=nums(a);return isE(x)?x:fin(x.reduce((s,y)=>s+y,0))},
    AVERAGE:a=>{const x=nums(a);if(isE(x))return x;return x.length?fin(x.reduce((s,y)=>s+y,0)/x.length):D},
    MIN:a=>{const x=nums(a);if(isE(x))return x;return x.length?Math.min(...x):0},
    MAX:a=>{const x=nums(a);if(isE(x))return x;return x.length?Math.max(...x):0},
    COUNT:a=>{let n=0;for(const x of a){const q=rect(x);if(q){for(const v of cellsOf(q))if(v===+v)n++}else{const v=ev(x);const t=typeof v;if(t[0]=='n'||t[0]=='b')n++;else if(t[0]=='s'&&!isE(toN(v)))n++}}return n},
    IF:a=>{const c=toB(ev(a[0]));if(isE(c))return c;return c?ev(a[1]):a[2]?ev(a[2]):false},
    VLOOKUP:a=>{const v=ev(a[0]);if(isE(v))return v;if(v===null)return A;const q=rect(a[1]);if(!q)return V;const col=wh(toN(ev(a[2])));if(isE(col))return col;const ap=a[3]?toB(ev(a[3])):true;if(isE(ap))return ap;if(col<1||col>q[2]-q[0]+1)return col<1?V:R;const k=look(v,cellsOf([q[0],q[1],q[0],q[3]]),ap?1:0);return k<0?A:get(q[0]+col-1,q[1]+k)},
    INDEX:a=>{const q=rect(a[0]);if(!q)return V;let r=wh(toN(ev(a[1])));if(isE(r))return r;let c=1;if(a[2]){c=wh(toN(ev(a[2])));if(isE(c))return c}else if(q[1]===q[3]&&q[2]>q[0]){c=r;r=1}if(r<1||c<1||r>q[3]-q[1]+1||c>q[2]-q[0]+1)return r<1||c<1?V:R;return get(q[0]+c-1,q[1]+r-1)},
    MATCH:a=>{const v=ev(a[0]);if(isE(v))return v;if(v===null)return A;const q=rect(a[1]);if(!q)return V;let t=1;if(a[2]){t=wh(toN(ev(a[2])));if(isE(t))return t;t=Math.sign(t)}if(q[3]>q[1]&&q[2]>q[0])return A;const k=look(v,cellsOf(q),t);return k<0?A:k+1},
    CONCAT:a=>{let s='';for(const x of a){const q=rect(x);const vs=q?cellsOf(q):[ev(x)];for(const v of vs){const t=toT(v);if(isE(t))return t;s+=t}}return s},
    LEFT:a=>side(a,1),
    RIGHT:a=>side(a,0),
    LEN:a=>{const t=toT(ev(a[0]));return isE(t)?t:t.length},
    DATE:a=>{const p=[];for(const x of a){const v=wh(toN(ev(x)));if(isE(v))return v;p.push(v)}const[y,m,d]=p;if(y<1900||y>9999)return U;const s=Date.UTC(y,m-1,d)/864e5+25569;return s<61||s>2958465?U:s},
    YEAR:a=>part(a,0),
    MONTH:a=>part(a,1),
    DAY:a=>part(a,2)
  };
  return order.map(ref=>ref+'\t'+fmt(get(ref.charCodeAt(0)-64,+ref.slice(1)))+'\n').join('');
}
for(const id of readdirSync(I).sort()){
  const o=O+'/'+id;
  mkdirSync(o,{recursive:true});
  writeFileSync(o+'/values.txt',workbook(readFileSync(I+'/'+id+'/workbook.txt','utf8')));
}
