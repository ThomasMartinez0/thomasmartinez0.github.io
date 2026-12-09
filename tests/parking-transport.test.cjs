'use strict';

/* Exhaustive, independent checks of the parking transport embedded in the applet.
 * Run with: node tests/parking-transport.test.cjs
 * The test enumerates Coxeter-word objects directly; it does not obtain the
 * expected target set by running the proposed bijection backwards.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {performance} = require('node:perf_hooks');
const HTML = path.resolve(__dirname, '../_pages/deogram-first-elbows.html');
const clone = value => JSON.parse(JSON.stringify(value));
const eq = (actual, expected, note) => assert.deepEqual(clone(actual), clone(expected), note);
const gcd = (a,b) => b ? gcd(b,a%b) : a;
const key = (v,bits) => v.join(',')+'|'+bits.join('');

function loadEngine() {
  const html=fs.readFileSync(HTML,'utf8');
  const match=html.match(/<script\b[^>]*\bid=["']worker-code["'][^>]*>([\s\S]*?)<\/script>/i);
  assert.ok(match,'Embedded worker-code was not found.');
  const messages=[];
  const sandbox={console,performance,postMessage:message=>messages.push(clone(message))};
  sandbox.self=sandbox;
  vm.createContext(sandbox);
  vm.runInContext(match[1],sandbox,{filename:'embedded-worker.js',timeout:10000});
  const api=sandbox.ValleyTransport;
  for (const name of ['createParkingReplay','fromCoxParking','validateParking'])
    assert.equal(typeof api?.[name],'function','Missing API '+name);
  return {api,sandbox,messages};
}

function* combinations(values,count,start=0,prefix=[]) {
  if (!count) {yield prefix.slice();return;}
  for(let i=start;i<=values.length-count;i++) {
    prefix.push(values[i]);yield* combinations(values,count-1,i+1,prefix);prefix.pop();
  }
}
function* northColumns(n,p,columns=[0]) {
  const y=columns.length;
  if(y===n) {yield columns.slice();return;}
  for(let x=columns[y-1];n*x<p*y;x++) {
    columns.push(x);yield* northColumns(n,p,columns);columns.pop();
  }
}
function* pathLabelings(columns) {
  const sizes=[];
  for(let i=0;i<columns.length;) {
    let j=i+1;while(j<columns.length&&columns[j]===columns[i])j++;
    sizes.push(j-i);i=j;
  }
  function* distribute(remaining,run,labels) {
    if(run===sizes.length) {yield labels;return;}
    for(const chosen of combinations(remaining,sizes[run])) {
      const chosenSet=new Set(chosen);
      yield* distribute(remaining.filter(x=>!chosenSet.has(x)),run+1,labels.concat(chosen));
    }
  }
  yield* distribute(Array.from({length:columns.length},(_,i)=>i+1),0,[]);
}
function* parkingFunctions(n,p) {
  for(const columns of northColumns(n,p))
    for(const labels of pathLabelings(columns))yield {columns,labels};
}
function valley(n,p) {
  const entries=[];
  for(let s=1;s<n;s++)entries.push({s,column:0,up:true});
  for(let x=1;x<p;x++) {
    const heights=[];
    for(let s=1;s<n;s++)if(n*x<p*s)heights.push(s);
    for(const s of heights.slice().reverse())entries.push({s,column:x,up:false});
    for(const s of heights)entries.push({s,column:x,up:true});
  }
  return entries;
}
function encodeValley(n,p,columns,labels) {
  return valley(n,p).map(({s,column,up}) =>
    columns[s]===column && up===(labels[s-1]<labels[s]) ? 0 : 1);
}
function coxeter(n,p) {
  return Array.from({length:p*(n-1)},(_,i)=>1+i%(n-1));
}

/* Target enumeration chooses every possible set of n-1 omitted letters, checks
 * its kept product, and finds ALL initial labellings satisfying the comparison
 * inequalities at the omitted letters by enumerating topological orders.
 */
function directCoxeterObjects(n,p) {
  const word=coxeter(n,p),indices=word.map((_,i)=>i),objects=new Set();
  let candidateMasks=0,identityMasks=0;
  for(const omitted of combinations(indices,n-1)) {
    candidateMasks++;
    const skip=new Set(omitted),state=Array.from({length:n},(_,i)=>i),pred=new Array(n).fill(0);
    for(let j=0;j<word.length;j++) {
      const i=word[j]-1;
      if(skip.has(j))pred[state[i+1]]|=1<<state[i];
      else [state[i],state[i+1]]=[state[i+1],state[i]];
    }
    if(state.some((v,i)=>v!==i))continue;
    identityMasks++;
    const labels=new Array(n),bits=word.map((_,i)=>skip.has(i)?0:1);
    function orders(remaining,label) {
      if(!remaining) {objects.add(key(labels,bits));return;}
      for(let i=0;i<n;i++)if((remaining&(1<<i))&&!(pred[i]&remaining)) {
        labels[i]=label;orders(remaining^(1<<i),label+1);
      }
    }
    orders((1<<n)-1,1);
  }
  return {objects,candidateMasks,identityMasks};
}
function checkState(n,word,bits,initial,note) {
  assert.equal(word.length,bits.length,note+' length');
  eq(initial.slice().sort((a,b)=>a-b),Array.from({length:n},(_,i)=>i+1),note+' labels');
  const order=Array.from(initial);
  let skipped=0;
  for(let j=0;j<word.length;j++) {
    const i=word[j]-1;
    assert.ok(Number.isInteger(i)&&i>=0&&i<n-1,note+' generator');
    if(bits[j]===0) {assert.ok(order[i]<order[i+1],note+' illegal skip '+(j+1));skipped++;}
    else {assert.equal(bits[j],1,note+' nonbinary');[order[i],order[i+1]]=[order[i+1],order[i]];}
  }
  eq(order,initial,note+' nonidentity kept product');
  assert.equal(skipped,n-1,note+' skip count');
}
function stateOf(frame,which='after') {
  return {word:clone(frame[which+'Word']),bits:clone(frame[which+'Bits']),v:clone(frame[which+'V'])};
}
function checkMove(n,frame,note) {
  const before=stateOf(frame,'before'),after=stateOf(frame);
  checkState(n,before.word,before.bits,before.v,note+' before');
  checkState(n,after.word,after.bits,after.v,note+' after');
  if(frame.kind==='start') {eq(after,before,note+' start');return;}
  const w=before.word.slice(),v=before.v.slice();
  if(frame.kind==='cycle-left'||frame.kind==='cycle-right') {
    const left=frame.kind==='cycle-left',end=left?0:w.length-1;
    if(before.bits[end]) {const i=w[end]-1;[v[i],v[i+1]]=[v[i+1],v[i]];}
    if(left)w.push(w.shift());else w.unshift(w.pop());
    const b=before.bits.slice();if(left)b.push(b.shift());else b.unshift(b.pop());
    eq(after.bits,b,note+' cycling mask');
  } else {
    eq(after.v,before.v,note+' noncycling relabelling');
    const i=frame.beforeFocus[0]-1;
    if(frame.kind==='commute') {
      assert.ok(Math.abs(w[i]-w[i+1])>1,note+' invalid commute');
      [w[i],w[i+1]]=[w[i+1],w[i]];
    } else {
      assert.equal(frame.kind,'braid',note+' move kind');
      assert.equal(w[i],w[i+2],note+' invalid triple');
      assert.equal(Math.abs(w[i]-w[i+1]),1,note+' invalid braid');
      const s=w[i],t=w[i+1];w[i]=t;w[i+1]=s;w[i+2]=t;
    }
  }
  eq(after.word,w,note+' moved word');eq(after.v,v,note+' moved v');
}
function checkFullTrace(n,replay,note) {
  const baseline=[];const permutationSteps=[];
  for(let step=0;step<=replay.total;step++) {
    const frame=replay.frame(step);
    checkMove(n,frame,note+' step '+step);
    baseline.push(stateOf(frame));
    if(step&&frame.beforeV.some((v,i)=>v!==frame.afterV[i]))permutationSteps.push(step);
  }
  eq(baseline[0],replay.initial,note+' first frame');
  eq(baseline[replay.total],replay.final,note+' last frame');
  for(let step=replay.total;step>=0;step--)
    eq(stateOf(replay.frame(step)),baseline[step],note+' backwards seek '+step);
  for(const step of [replay.total,0,Math.floor(replay.total/2),replay.total,1].filter(s=>s<=replay.total))
    eq(stateOf(replay.frame(step)),baseline[step],note+' nonmonotone seek '+step);
  let step=0;
  for(const expected of permutationSteps) {
    const next=replay.nextPermutation(step);
    assert.ok(next,note+' missing next permutation');
    assert.equal(next.step,expected,note+' wrong next permutation');
    eq(stateOf(next),baseline[expected],note+' next permutation state');
    step=expected;
  }
  assert.equal(replay.nextPermutation(step),null,note+' extra permutation change');
  assert.throws(()=>replay.frame(-1));assert.throws(()=>replay.frame(replay.total+1));
  return baseline.length;
}
function run(options={}) {
  const began=performance.now(),{api}=loadEngine(),results=[];
  let totalParking=0,totalCandidateMasks=0,checkedFrames=0;
  for(let n=2;n<=10;n++)for(let p=1;n+p<=11;p++) {
    if(gcd(n,p)!==1)continue;
    const start=performance.now(),target=directCoxeterObjects(n,p),images=new Set();
    const parks=Array.from(parkingFunctions(n,p));
    let moves=null;
    parks.forEach(({columns,labels},index)=>{
      const note=`(${n},${p}) PF ${index} ${columns} / ${labels}`;
      assert.equal(api.validateParking(n,p,columns,labels),true,note+' validation');
      const replay=api.createParkingReplay(n,p,columns,labels);
      const initial=clone(replay.initial),final=clone(replay.final);
      eq(initial.word,valley(n,p).map(x=>x.s),note+' initial word');
      eq(initial.bits,encodeValley(n,p,columns,labels),note+' valley encoding');
      eq(initial.v,labels,note+' starting labels');
      eq(final.word,coxeter(n,p),note+' final word');
      checkState(n,initial.word,initial.bits,initial.v,note+' initial');
      checkState(n,final.word,final.bits,final.v,note+' final');
      const image=key(final.v,final.bits);
      assert.ok(target.objects.has(image),note+' not in independent target');
      assert.ok(!images.has(image),note+' duplicate image');images.add(image);
      const inverse=api.fromCoxParking(n,p,final.bits,final.v);
      eq(inverse.columns,columns,note+' inverse columns');
      eq(inverse.labels,labels,note+' inverse labels');
      eq(inverse.initial,initial,note+' inverse initial');
      eq(inverse.final,final,note+' inverse final');
      if(index===0||index===parks.length-1||(n===3&&(p===2||p===5)))
        checkedFrames+=checkFullTrace(n,replay,note);
      if(moves===null)moves=replay.total;else assert.equal(replay.total,moves,note+' label-dependent plan');
      if(n===3&&p===5)assert.equal(replay.total,9,note+' special nine-move route');
      eq(replay.initial,initial,note+' mutated initial');eq(replay.final,final,note+' mutated final');
    });
    eq(Array.from(images).sort(),Array.from(target.objects).sort(),`(${n},${p}) exact target set`);
    assert.equal(parks.length,p**(n-1),`(${n},${p}) parking count`);
    results.push({n,p,parkingObjects:parks.length,candidateMasks:target.candidateMasks,
      identityMasks:target.identityMasks,moves,seconds:+((performance.now()-start)/1000).toFixed(3)});
    totalParking+=parks.length;totalCandidateMasks+=target.candidateMasks;
    if(options.verbose)console.log(JSON.stringify(results[results.length-1]));
  }
  const small=[
    {columns:[0,0,0],labels:[1,2,3],valley:[0,0,1,1],v:[1,2,3],bits:[0,1,0,1]},
    {columns:[0,0,1],labels:[1,2,3],valley:[0,1,1,0],v:[1,3,2],bits:[0,1,0,1]},
    {columns:[0,0,1],labels:[1,3,2],valley:[0,1,0,1],v:[2,1,3],bits:[1,0,1,0]},
    {columns:[0,0,1],labels:[2,3,1],valley:[0,1,0,1],v:[1,2,3],bits:[1,0,1,0]}
  ];
  for(const item of small) {
    const replay=api.createParkingReplay(3,2,item.columns,item.labels);
    eq(replay.initial.bits,item.valley,'Explicit (3,2) valley table');
    eq(replay.final.v,item.v,'Explicit (3,2) final labels');
    eq(replay.final.bits,item.bits,'Explicit (3,2) final mask');
  }
  for(const p of [1,2,5,10]) {
    const replay=api.createParkingReplay(1,p,[0],[1]);
    eq(replay.initial,{word:[],bits:[],v:[1]},'n=1 initial');
    eq(replay.final,{word:[],bits:[],v:[1]},'n=1 final');
    assert.equal(replay.total,0,'n=1 total');
    const inverse=api.fromCoxParking(1,p,[],[1]);
    eq(inverse.columns,[0],'n=1 inverse columns');eq(inverse.labels,[1],'n=1 inverse labels');
    checkedFrames+=checkFullTrace(1,replay,'n=1 boundary');
  }
  for(const args of [
    [3,2,[0,0,1],[1,1,3]], [3,2,[0,0,1],[0,2,3]], [3,2,[0,0,1],[1,2,4]],
    [3,2,[0,0,1],[2,1,3]], [3,2,[0,1,1],[1,2,3]], [3,2,[1,1,1],[1,2,3]],
    [3,2,[0,0,1],[1,2]], [3,2,[0,0,1],[1,2,2.5]], [2,2,[0,0],[1,2]],
    [0,2,[],[]], [3,0,[0,0,0],[1,2,3]]
  ])assert.throws(()=>api.validateParking(...args),'Reject invalid parking input '+JSON.stringify(args));
  assert.throws(()=>api.fromCoxParking(3,2,[0,0],[1,2,3]));
  assert.throws(()=>api.fromCoxParking(3,2,[0,0,0,0],[1,2,3]));
  assert.throws(()=>api.fromCoxParking(3,2,[0,1,0,1],[3,2,1]));
  assert.throws(()=>api.fromCoxParking(3,2,[0,1,0,1],[1,1,3]));
  return {passed:true,pairs:results.length,totalParking,totalCandidateMasks,checkedFrames,
    seconds:+((performance.now()-began)/1000).toFixed(3),results};
}
module.exports={run,loadEngine,directCoxeterObjects,parkingFunctions,checkState};
if(require.main===module)console.log(JSON.stringify(run({verbose:true}),null,2));
