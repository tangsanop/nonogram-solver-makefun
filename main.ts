import{mkdirSync as MK,readdirSync as RD,readFileSync as RF,writeFileSync as WF}from'node:fs';
import{join as JN}from'node:path';
const IN=process.env.MAKEFUN_INPUT_DIR??'/input',OUT=process.env.MAKEFUN_OUTPUT_DIR??'/output',IM=Math.imul,IA=Int8Array;
function solve(W,H,RC,CC,B){
const N=W*H,L=H+W,clues=[...RC,...CC],lc=[],ll=[];
for(let y=0;y<H;y++){const a=new Int32Array(W);for(let x=0;x<W;x++)a[x]=y*W+x;lc.push(a);ll.push(W);}
for(let x=0;x<W;x++){const a=new Int32Array(H);for(let y=0;y<H;y++)a[y]=y*W+x;lc.push(a);ll.push(H);}
const perp=(l,p)=>l<H?H+p:p;
const autos=clues.map(cl=>{const k=cl.length,off=[];let S=0;for(let j=0;j<k;j++){off.push(S);S+=cl[j]+1;}const FIN=S;S++;const tr=new Int32Array(S*2).fill(-1);for(let j=0;j<k;j++)for(let t=0;t<=cl[j];t++){const s=off[j]+t;if(t===0)tr[s*2]=s;if(t===cl[j])tr[s*2]=j+1<k?off[j+1]:FIN;if(t<cl[j])tr[s*2+1]=s+1;}tr[FIN*2]=FIN;const ac=new Uint8Array(S);ac[FIN]=1;if(k>0)ac[off[k-1]+cl[k-1]]=1;return{k,S,tr,ac};});
const maxN=Math.max(W,H),maxS=Math.max(...autos.map(a=>a.S));
const canE=new Uint8Array(maxN),prefE=new Int32Array(maxN+1),diff=new Int32Array(maxN+1);
const G=new Uint8Array((maxN+1)*64),Hh=new Uint8Array((maxN+1)*64),GB=new Uint8Array((maxN+1)*64),HB=new Uint8Array((maxN+1)*64);
const cache=new Map();
function lineSolve(l,gd,enq){
const cells=lc[l],n=ll[l],clue=clues[l],k=clue.length,Wd=k+1;
B.work-=n*6;if(B.work<=0){B.out=1;return-1;}
let h1=2166136261^l,h2=42424242+l,h3=97+l*131;
for(let i=0;i<n;i++){const v=gd[cells[i]];h1=IM(h1^v,16777619);h2=IM(h2+v*(i+7),31);h3=IM(h3^(v+i*3),2654435761);}
const key=h1+':'+h2+':'+h3,hit=cache.get(key),ap=ch=>{for(let j=0;j<ch.length;j+=2){const i=ch[j];gd[cells[i]]=ch[j+1];enq(perp(l,i));}};
if(hit!==undefined){
if(hit===-1)return-1;
let valid=1;
for(let j=0;j<hit.length;j+=2){const gv=gd[cells[hit[j]]];if(gv!==0&&gv!==hit[j+1]){valid=0;break;}}
if(valid){ap(hit);return 0;}
}
B.work-=n*(k+2)*3;if(B.work<=0){B.out=1;return-1;}
prefE[0]=0;
for(let i=0;i<n;i++){const v=gd[cells[i]];canE[i]=v===1?0:1;prefE[i+1]=prefE[i]+(v===2?1:0);}
for(let i=0;i<=n;i++)for(let j=0;j<=k;j++){const id=i*Wd+j;
if(i===0){G[id]=j===0?1:0;Hh[id]=0;continue;}
G[id]=canE[i-1]&&(G[(i-1)*Wd+j]||Hh[(i-1)*Wd+j])?1:0;
if(j>0){const c=clue[j-1],s=i-c;Hh[id]=s>=0&&prefE[i]-prefE[s]===0&&G[s*Wd+j-1]?1:0;}else Hh[id]=0;}
if(!G[n*Wd+k]&&!Hh[n*Wd+k]){cache.set(key,-1);return-1;}
for(let i=n;i>=0;i--)for(let j=k;j>=0;j--){const id=i*Wd+j;
if(i===n){GB[id]=j===k?1:0;HB[id]=0;continue;}
GB[id]=canE[i]&&(GB[(i+1)*Wd+j]||HB[(i+1)*Wd+j])?1:0;
if(j<k){const c=clue[j],e=i+c;HB[id]=e<=n&&prefE[e]-prefE[i]===0&&GB[e*Wd+j+1]?1:0;}else HB[id]=0;}
diff.fill(0,0,n+1);
for(let j=0;j<k;j++){const c=clue[j];for(let s=0;s+c<=n;s++){if(G[s*Wd+j]&&GB[(s+c)*Wd+j+1]&&prefE[s+c]-prefE[s]===0){diff[s]++;diff[s+c]--;}}}
let run=0;const ch=[];
for(let i=0;i<n;i++){run+=diff[i];const cf=run>0;let ce=0;
if(canE[i]){for(let j=0;j<=k;j++){if((G[i*Wd+j]||Hh[i*Wd+j])&&(GB[(i+1)*Wd+j]||HB[(i+1)*Wd+j])){ce=1;break;}}}
if(!cf&&!ce){cache.set(key,-1);return-1;}
if(gd[cells[i]]===0){if(cf&&!ce)ch.push(i,1);else if(!cf&&ce)ch.push(i,2);}}
if(cache.size>3e5)cache.clear();
cache.set(key,ch);
ap(ch);
return 0;
}
const pq=new Int32Array(65536),pinq=new Int32Array(L);
let pqGen=0;
function propagate(gd,init){
pqGen++;let qh=0,qt=0;
const enq=l=>{if(pinq[l]!==pqGen){pinq[l]=pqGen;pq[qt++]=l;}};
for(const l of init)enq(l);
while(qh<qt){const l=pq[qh++];pinq[l]=0;if(lineSolve(l,gd,enq)<0)return false;}
return true;
}
const allLines=()=>[...Array(L).keys()];
const cntU=gd=>{let c=0;for(let i=0;i<N;i++)if(!gd[i])c++;return c;};
const F=new Float64Array((maxN+1)*maxS),Bb=new Float64Array((maxN+1)*maxS),w1a=new Float64Array(maxN);
const sig=x=>1/(1+Math.exp(-x));
function bpLine(l,gd,inc,out){
const cells=lc[l],n=ll[l],{S,tr,ac}=autos[l];
B.work-=n*S*3;if(B.work<=0){B.out=1;return 0;}
for(let i=0;i<n;i++){const id=cells[i];w1a[i]=gd[id]===1?1-1e-12:gd[id]===2?1e-12:sig(inc[id]+B.r[id]);}
for(let s=0;s<S;s++)F[s]=s===0?1:0;
for(let i=0;i<n;i++){const bs=i*S,nb=(i+1)*S,w1=w1a[i],w0=1-w1;
for(let s=0;s<S;s++)F[nb+s]=0;
let sum=0;
for(let s=0;s<S;s++){const fv=F[bs+s];if(!fv)continue;const e=tr[s*2],f=tr[s*2+1];if(e>=0)F[nb+e]+=fv*w0;if(f>=0)F[nb+f]+=fv*w1;}
for(let s=0;s<S;s++)sum+=F[nb+s];
if(sum>0)for(let s=0;s<S;s++)F[nb+s]/=sum;}
for(let s=0;s<S;s++)Bb[n*S+s]=ac[s]?1:0;
for(let i=n-1;i>=0;i--){const bs=i*S,nb=(i+1)*S,w1=w1a[i],w0=1-w1;let sum=0;
for(let s=0;s<S;s++){let v=0;const e=tr[s*2],f=tr[s*2+1];if(e>=0)v+=w0*Bb[nb+e];if(f>=0)v+=w1*Bb[nb+f];Bb[bs+s]=v;sum+=v;}
if(sum>0)for(let s=0;s<S;s++)Bb[bs+s]/=sum;}
for(let i=0;i<n;i++){const id=cells[i];if(gd[id])continue;const bs=i*S,nb=(i+1)*S,w1=w1a[i],w0=1-w1;let q1=0,q0=0;
for(let s=0;s<S;s++){const fv=F[bs+s];if(!fv)continue;const e=tr[s*2],f=tr[s*2+1];if(e>=0)q0+=fv*w0*Bb[nb+e];if(f>=0)q1+=fv*w1*Bb[nb+f];}
const tot=q0+q1;if(tot<=0)continue;
let q=q1/tot;q=q<1e-12?1e-12:q>1-1e-12?1-1e-12:q;
const ext=Math.log(q/(1-q))-inc[id]-B.r[id];
let nv=B.damp*out[id]+(1-B.damp)*ext;out[id]=nv<-30?-30:nv>30?30:nv;}
}
function runBP(gd,mR,mC,sw){
const lu=new Int32Array(L);
for(let l=0;l<L;l++){const cells=lc[l];let c=0;for(let i=0;i<cells.length;i++)if(!gd[cells[i]])c++;lu[l]=c;}
for(let s=0;s<sw;s++){
for(let y=0;y<H;y++)if(lu[y])bpLine(y,gd,mC,mR);
for(let x=0;x<W;x++)if(lu[H+x])bpLine(H+x,gd,mR,mC);
if(B.out)break;
if(B.gamma){for(let i=0;i<N;i++)if(!gd[i]){const b=mR[i]+mC[i]+B.r[i];let nv=B.r[i]+B.gamma*b;B.r[i]=nv<-25?-25:nv>25?25:nv;}}
}
}
const ABORT={a:1};
const hashG=gd=>{let h1=2166136261,h2=42424242;for(let i=0;i<N;i++){h1=IM(h1^gd[i],16777619);h2=IM(h2+gd[i]*(i+7),31);}return h1+':'+h2;};
const buildCand=(gd,mR,mC)=>{const c=[];for(let i=0;i<N;i++)if(!gd[i]){const b=mR[i]+mC[i]+B.r[i];c.push([Math.abs(b),i,b>0?1:2]);}c.sort((a,b)=>b[0]-a[0]||a[1]-b[1]);return c;};
function probePass(gd){
const lu=new Int32Array(L);
for(let l=0;l<L;l++){const cells=lc[l];let c=0;for(let i=0;i<cells.length;i++)if(!gd[cells[i]])c++;lu[l]=c;}
const cand=[];
for(let i=0;i<N;i++)if(!gd[i]){const y=(i/W)|0,x=i%W;cand.push([Math.min(lu[y],lu[H+x]),i]);}
cand.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
let changed=false,best=null;
const limit=Math.min(cand.length,96);
for(let ci=0;ci<limit;ci++){
if(B.out)return ABORT;
const idx=cand[ci][1];if(gd[idx])continue;
const y=(idx/W)|0,x=idx%W,init=[y,H+x];
const gA=IA.from(gd);gA[idx]=1;
if(!propagate(gA,init)){if(B.out)return ABORT;gd[idx]=2;if(!propagate(gd,init))return B.out?ABORT:{ok:false};changed=true;continue;}
const gB=IA.from(gd);gB[idx]=2;
if(!propagate(gB,init)){if(B.out)return ABORT;gd[idx]=1;if(!propagate(gd,init))return B.out?ABORT:{ok:false};changed=true;continue;}
let inter=0;const il=[];
for(let i=0;i<N;i++)if(!gd[i]&&gA[i]&&gA[i]===gB[i]){gd[i]=gA[i];inter++;il.push((i/W)|0,H+(i%W));}
if(inter){changed=true;if(!propagate(gd,il))return B.out?ABORT:{ok:false};}
const base=cntU(gd),g1=base-cntU(gA),g2=base-cntU(gB),sc=Math.min(g1,g2)*1000+g1+g2;
if(!best||sc>best.sc)best={gA,gB,g1,g2,sc};
}
return{ok:true,changed,best};
}
const cntB=new Int32Array((maxN+1)*maxS);
function pCount(l,gd,cap){
const cells=lc[l],n=ll[l],{S,tr,ac}=autos[l];
B.work-=n*S;if(B.work<=0){B.out=1;return cap+1;}
for(let s=0;s<S;s++)cntB[n*S+s]=ac[s]?1:0;
for(let i=n-1;i>=0;i--){const v=gd[cells[i]],bs=i*S,nb=(i+1)*S;
for(let s=0;s<S;s++){let c=0;const e=tr[s*2],f=tr[s*2+1];if(v!==1&&e>=0)c+=cntB[nb+e];if(v!==2&&f>=0)c+=cntB[nb+f];cntB[bs+s]=c>cap?cap+1:c;}}
return cntB[0];
}
function genPl(l,gd,mR,mC){
const cells=lc[l],n=ll[l],{S,tr,ac}=autos[l],out=[],cur=new IA(n);
pCount(l,gd,1e9);
const dfs=(i,s)=>{
if(out.length>40)return;
if(i===n){if(ac[s])out.push(IA.from(cur));return;}
const v=gd[cells[i]],e=tr[s*2],f=tr[s*2+1],bel=mR[cells[i]]+mC[cells[i]]+B.r[cells[i]],order=bel>0?[1,0]:[0,1];
for(const val of order){
if(val===1&&v!==2&&f>=0&&cntB[(i+1)*S+f]>0){cur[i]=1;dfs(i+1,f);}
if(val===0&&v!==1&&e>=0&&cntB[(i+1)*S+e]>0){cur[i]=2;dfs(i+1,e);}
}};
dfs(0,0);return out;
}
function tail(gd,mR,mC){
if(B.out)return ABORT;
const unk=cntU(gd);if(unk===0)return gd;
const key=hashG(gd)+':'+unk;
if(B.seen.has(key))return null;
B.seen.add(key);
if(unk<B.bestUnk){B.bestUnk=unk;B.best=IA.from(gd);}
const pr=probePass(gd);
if(pr===ABORT)return ABORT;
if(!pr.ok)return null;
if(cntU(gd)===0)return gd;
if(pr.changed)return tail(gd,mR,mC);
let bl=-1,bc=1e9;
for(let l=0;l<L;l++){let has=false;const cells=lc[l];for(let i=0;i<cells.length;i++)if(!gd[cells[i]]){has=true;break;}if(!has)continue;
const c=pCount(l,gd,40);if(B.out)return ABORT;if(c<bc){bc=c;bl=l;if(c<=2)break;}}
if(bl>=0&&bc<=40){
const pls=genPl(bl,gd,mR,mC),cells=lc[bl];
const scored=pls.map(pl=>{let sc=0;for(let i=0;i<cells.length;i++){const bel=mR[cells[i]]+mC[cells[i]]+B.r[cells[i]];sc+=pl[i]===1?bel:-bel;}return[sc,pl];}).sort((a,b)=>b[0]-a[0]);
for(const[,pl]of scored){
const g2=IA.from(gd),init=[];
for(let i=0;i<cells.length;i++)if(g2[cells[i]]!==pl[i]){g2[cells[i]]=pl[i];init.push(perp(bl,i));}
if(!propagate(g2,init)){if(B.out)return ABORT;continue;}
const r=tail(g2,mR,mC);if(r===ABORT)return ABORT;if(r)return r;
}
return null;
}
const b=pr.best;if(!b)return null;
const first=b.g1>=b.g2?b.gA:b.gB,second=b.g1>=b.g2?b.gB:b.gA;
const r1=tail(first,mR,mC);if(r1)return r1;
return tail(second,mR,mC);
}
function applyGreedy(gd,batch){
const g=IA.from(gd);
for(const[c,val]of batch){
if(g[c]===val)continue;
if(g[c]===3-val)return null;
const y=(c/W)|0,x=c%W;g[c]=val;
if(!propagate(g,[y,H+x])){if(B.out)return ABORT;g[c]=3-val;if(!propagate(g,[y,H+x]))return B.out?ABORT:null;}
}
return g;
}
function applyBatch(gd,batch,mR,mC,until){
const stack=[{g:gd,bi:0,stage:0}];
while(stack.length){
if(B.out)return ABORT;
if(B.work<until)return ABORT;
const f=stack[stack.length-1];
if(f.bi>=batch.length){const r=solveRec(f.g,mR,mC,0);if(r)return r;stack.pop();continue;}
if(f.stage>=2){stack.pop();continue;}
const c=batch[f.bi][0],v=f.stage===0?batch[f.bi][1]:3-batch[f.bi][1];
f.stage++;
const g2=IA.from(f.g);
if(g2[c]===0){g2[c]=v;const y=(c/W)|0,x=c%W;if(!propagate(g2,[y,H+x])){if(B.out)return ABORT;continue;}}
if(g2[c]!==v)continue;
stack.push({g:g2,bi:f.bi+1,stage:0});
}
return null;
}
function bpSearch(gd,mR,mC){
while(true){
if(B.out)return ABORT;
const unk=cntU(gd);if(unk===0)return gd;
if(unk<B.bestUnk){B.bestUnk=unk;B.best=IA.from(gd);}
if(unk<=1200)return tail(gd,mR,mC);
const sw=B.first?24:8;B.first=false;
runBP(gd,mR,mC,sw);if(B.out)return ABORT;
const cand=buildCand(gd,mR,mC),batch=[];
for(const c of cand)if(c[0]>B.thr&&batch.length<512)batch.push([c[1],c[2]]);
if(batch.length){const g=applyGreedy(gd,batch);if(g===ABORT)return ABORT;if(!g)return null;gd=g;continue;}
const key='b'+hashG(gd)+':'+unk;
if(B.seen.has(key))return null;
B.seen.add(key);
const bc=cand[cand.length-1],c=bc[1],val=bc[2],y=(c/W)|0,x=c%W;
for(const v of[val,3-val]){
const g2=IA.from(gd);g2[c]=v;
if(!propagate(g2,[y,H+x])){if(B.out)return ABORT;continue;}
const r=bpSearch(g2,mR,mC);if(r===ABORT)return ABORT;if(r)return r;
}
return null;
}
}
function solveRec(gd,mR,mC){
if(B.out)return ABORT;
if(B.strat===2)return bpSearch(gd,mR,mC);
const unk=cntU(gd);if(unk===0)return gd;
if(unk<B.bestUnk){B.bestUnk=unk;B.best=IA.from(gd);}
if(unk<=1200)return tail(gd,mR,mC);
const sw=B.first?24:6;B.first=false;
runBP(gd,mR,mC,sw);if(B.out)return ABORT;
const cand=buildCand(gd,mR,mC);
let batch=[];
for(const c of cand)if(c[0]>B.thr&&batch.length<B.cap)batch.push([c[1],c[2]]);
if(!batch.length)for(const c of cand)if(c[0]>2&&batch.length<Math.min(B.cap,32))batch.push([c[1],c[2]]);
if(!batch.length&&cand.length)batch=[[cand[0][1],cand[0][2]]];
const r=applyBatch(gd,batch,mR,mC,B.work-3e7);
if(r===ABORT&&!B.out&&B.cap>1){const sv=B.cap;B.cap=Math.max(1,sv>>2);const r2=solveRec(gd,mR,mC);B.cap=sv;return r2;}
return r;
}
const g0=new IA(N);
if(!propagate(g0,allLines()))return g0;
B.best=IA.from(g0);B.bestUnk=cntU(g0);
if(B.bestUnk===0)return g0;
let seedBase=(W*131+H*17)>>>0;
for(const cl of clues)for(const v of cl)seedBase=(IM(seedBase,33)+v)>>>0;
const ATT='0,.3,512,6,0,0;0,.5,256,5,.7,0;0,.2,384,7,1.4,0;2,.3,512,6,0,0;0,.4,128,4,2.2,0;0,.3,512,6,0,0;0,.6,256,5.5,3,0;2,.5,512,5,2,0;0,.6,256,5.5,5,0;2,.6,512,8,3,0;0,.3,128,3.5,7,0;0,.5,512,6,2,.05;0,.5,512,6.5,9,0;2,.2,512,4,8,0;0,.2,96,4.5,11,0;2,.4,512,7,4,0;0,.45,320,5.2,13,0;0,.4,448,6,4,0;0,.35,160,4.2,15,0;2,.3,512,5,6,.05;0,.55,448,6.2,17,0;2,.5,512,10,12,0;0,.3,32,4,19,0;2,.35,512,6,16,.04;0,.3,512,6,21,.03;2,.45,512,5,20,0;2,.3,512,9,24,0;0,.4,256,5,26,0;2,.55,512,6,28,.06;0,.3,512,6,6,0;2,.25,512,7,32,0;0,.3,384,6,34,0;2,.5,512,4,36,0;2,.4,512,8,40,0'.split(';').map(s=>s.split(',').map(Number));
for(let a=B.attemptFrom;a<Math.min(ATT.length,B.attemptFrom+1);a++){
const at=ATT[a];
B.strat=at[0];B.damp=at[1];B.cap=at[2];B.thr=at[3];B.first=true;B.gamma=at[5];B.r=new Float64Array(N);B.seen=new Set();
const allowance=Math.min(B.aw,B.global.left);
if(allowance<=0)break;
B.work=allowance;B.out=false;
const mR=new Float64Array(N),mC=new Float64Array(N);
if(at[4]){let s=(seedBase+a*2654435761)>>>0;const rnd=()=>{s=(IM(s,1664525)+1013904223)>>>0;return s/4294967296;};
for(let i=0;i<N;i++){mR[i]+=(rnd()-.5)*at[4];mC[i]+=(rnd()-.5)*at[4];}}
let r;
try{r=solveRec(IA.from(g0),mR,mC);}catch(e){r=ABORT;}
B.global.left-=allowance-B.work;if(B.global.left<0)B.global.left=0;
if(r&&r!==ABORT){
const chk=IA.from(r);B.work=1e12;B.out=false;
if(propagate(chk,allLines())&&cntU(chk)===0)return r;
}
}
return B.best;
}
function parse(t){
const L=t.trim().split('\n'),[W,H]=L[0].split(' ').map(Number),cl=s=>s.trim()==='0'?[]:s.trim().split(' ').map(Number);
return{W,H,rows:L.slice(1,1+H).map(cl),cols:L.slice(1+H,1+H+W).map(cl)};
}
const jobs=RD(IN).sort().map(id=>({id,p:parse(RF(JN(IN,id,'puzzle.txt'),'utf8')),grid:null}));
const unsolved=g=>{for(let i=0;i<g.length;i++)if(!g[i])return true;return false;};
const mkB=(aw,af,g)=>({work:aw,aw,global:g,out:false,attemptFrom:af,first:true,best:null,bestUnk:1e9,damp:.3,cap:512,thr:6,gamma:0,r:null,strat:0,seen:null});
const GB={left:105e7};
for(let round=0;round<32;round++){
const rw=round<2?[3e8,2e8][round]:round<24?(22+4*(round-2))*1e7:(round-17)*1e8;
for(const job of jobs){
if(job.grid&&!unsolved(job.grid))continue;
if(GB.left<=0)break;
const g=solve(job.p.W,job.p.H,job.p.rows,job.p.cols,mkB(rw,round,GB));
if(!job.grid||!unsolved(g))job.grid=g;
else{let u1=0,u2=0;for(let i=0;i<g.length;i++){if(!job.grid[i])u1++;if(!g[i])u2++;}if(u2<u1)job.grid=g;}
}
}
for(const job of jobs){
const{p,grid}=job,out=[];
for(let y=0;y<p.H;y++){let s='';for(let x=0;x<p.W;x++)s+=grid[y*p.W+x]===1?'#':'.';out.push(s);}
MK(JN(OUT,job.id),{recursive:true});
WF(JN(OUT,job.id,'solution.txt'),out.join('\n')+'\n');
}
