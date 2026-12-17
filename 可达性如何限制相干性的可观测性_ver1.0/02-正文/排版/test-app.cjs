const {chromium}=require('playwright')
const assert=require('node:assert/strict'),fs=require('node:fs'),p=require('node:path'),{pathToFileURL}=require('node:url')
const temp=p.join(__dirname,'rebuild')
fs.mkdirSync(temp,{recursive:true})
const path=p.resolve(__dirname,'../../04-实验/观测实验.html')
;(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_EXE||undefined,headless:true})
 try{
 const pg=await browser.newPage({viewport:{width:1230,height:1220},offline:true})
 let errors=[]
 pg.on('pageerror',e=>{console.log('error',e);errors.push(e)})
 pg.on('requestfailed',r=>errors.push(r.url().slice(0,100)))
 await pg.goto(pathToFileURL(path).href)
 await pg.evaluate(async()=>{await document.fonts.ready})
 const click=async s=>pg.locator(s).click({timeout:2500}),read=async id=>pg.locator('#'+id).textContent({timeout:1500})
 async function slide(id,num){await pg.evaluate(([id,num])=>{let el=document.getElementById(id);el.value=num;el.dispatchEvent(new Event('input'))},[id,num])}
 async function shot(key){await pg.screenshot({path:p.join(temp,key+'.png'),fullPage:true})}
 await shot('switch')
 assert.equal(await read('pbest'),'68.75%')
 await pg.locator('#phase').selectOption('0')
 let positive=[]
 for(let n of [1,0,5]){
    await click('[data-lamps="'+n+'"]')
    let pair=[]
    for(let i of [0,1]){
      await click('[data-side="'+i+'"]');await click('#all')
      pair.push(await read('pbest'))
    }
    positive.push(pair)
 }
 console.log('20 点全同相，依次一灯可达、一灯静态、五灯可达',positive)
 assert.deepEqual(positive,[['93.75%','90%'],['93.75%','96.875%'],['93.75%','96.875%']])
 await click('#resetA')
 assert.equal(await read('pbest'),'68.75%')
 await click('[data-lamps="0"]');assert.equal(await read('pbest'),'50%')
 assert.equal(await read('stops'),'128 张')
 assert.equal(await pg.locator('#law').isDisabled(),true)
 await click('[data-side="1"]');assert.equal(await read('pbest'),'75%')
 await click('#oneCycle');assert.equal(await read('pbest'),'50%');await click('#twoCycles');assert.equal(await read('pbest'),'75%')
 await click('[data-lamps="1"]');assert.equal(await read('pbest'),'50%')
 await click('#resetA')
 await click('[data-lamps="5"]');assert.equal(await read('pbest'),'50%')
 await click('#oneCycle');assert.equal(await read('pbest'),'50%')
 await click('#twoCycles');assert.equal(await read('pbest'),'75%')
 await click('#missing');assert.equal(await read('pbest'),'50%')
 await click('[data-wire="19"]');assert.equal(await read('pbest'),'75%')
 await click('#tag');assert.equal(await read('pbest'),'50%')
 await click('#tag');await slide('noise',10)
 assert.equal(await read('pbest'),'54.194304%')
 await click('#resetA')
 let grid=await pg.evaluate(()=>{
   const out=[]
   for(let n of [1,5])for(let m of whole){
     const list=terms(n,true,true);let c=0,k=100,q=m
     do{let res=visible(list,q,0,false)
        if(res.pairs){c++;k=Math.min(k,pop(q))}
        q=(q-1)&m
     }while(q!==m)
     out.push([n,c,k])
   }return out
 })
 assert.deepEqual(grid,[[1,721,4],[1,0,100],[5,0,100],[5,4,8]])
 console.log('20 点完整子集',grid)
 await click('[data-target="threshold"]');await shot('threshold')
 let roots=await pg.evaluate(()=>[rootOf(.1,0),rootOf(.1,1),mus(.63,.1,0),mus(.63,.1,1)])
 assert(Math.abs(roots[0]-.629053443206213)<1e-12&&Math.abs(roots[1]-.631095529304013)<1e-12&&roots[2]>0&&roots[3]<0)
 console.log('临界值', roots)
 await click('#set50');assert((await read('thNote')).includes('75%'))
 await click('#set63')
 await click('[data-target="chain"]');await shot('chain')
 assert.equal(await read('cF'),'36');assert.equal(await read('cH'),'83');assert.equal(await read('checks'),'0')
 await click('#c55');assert.equal(await read('checks'),'48');assert.equal(await read('cF'),'83')
 console.log('千段固定样本',await read('cF'),await read('cH'),await read('checks'))
 await slide('rate',100);assert.equal(await read('checks'),'1000')
 await slide('rate',0);assert.equal(await read('checks'),'0')
 await click('[data-idx="0"]');assert.equal(await read('cC'),'1')
 await click('#origSample');await pg.locator('#chain details').first().locator('summary').click()
 await click('#readMask');let saved=await pg.locator('#encoded').inputValue()
 assert.equal(saved.replace(/\s/g,'').length,1000)
 await pg.locator('#encoded').fill('F'.repeat(1000));await click('#applyMask');assert.equal(await read('checks'),'1000')
 await pg.locator('#encoded').fill(saved);await click('#applyMask');assert.equal(await read('checks'),'0')
 await click('#newSample');await click('#origSample')
 await pg.locator('#chain details').first().locator('summary').click()
 await click('[data-target="copies"]');await shot('copies')
 assert((await read('complexText')).includes('327/512'))
 await slide('howmany',5);assert((await read('complexText')).includes('353/512'))
 await click('#redraw');assert((await read('complexText')).includes('1/2'))
 assert.equal(await read('pPhi'),'100%')
 await slide('phi',270);assert.equal(await read('pPhi'),'0%')
 console.log('相位与份数通过')

 await click('[data-target="shared"]')
 await shot('shared')
 assert.equal(await read('maxPQ'),'52.777778%')
 assert.equal(await read('pOld'),await read('qFull'))
 await click('#hideOld')
 assert.equal(await read('pOld'),'50%');assert.equal(await read('qFull'),'54.166667%')
 await click('#hideFull')
 assert.equal(await read('pOld'),'58.333333%');assert.equal(await read('qFull'),'50%')
 await click('#apart');assert.equal(await read('maxPQ'),'50%')
 await click('#realBoth');assert.equal(await read('maxPQ'),'58.333333%')
 await click('#threeBoth');assert.equal(await read('maxPQ'),'56.25%');assert.equal(await read('qFull'),'55.208333%')
 await click('#fourBoth');assert.equal(await read('maxPQ'),'54.166667%')
 await click('#balance')
 const gains=await pg.evaluate(()=>{
   let worst=0,sw=0,low=1
   for(let x=0;x<=300;x++){
     let t=x/1200,H=param(Math.acos(Math.sqrt(t))*180/Math.PI)
     let [a,b]=readPanel(H,4),[c,d]=readPanel(H,8)
     worst=Math.max(worst,Math.abs(a-2/3),Math.abs(b-.5-(1-4*t)/12),Math.abs(c-.5-t/6),Math.abs(d-5/8))
   }
   for(let x=0;x<500;x++){
     let H=matrixOf(()=>Math.random()*360)
     let [a,b]=readPanel(H,4),[c,d]=readPanel(H,8)
     sw=Math.max(sw,b+1/24-a,c+1/48-d)
     low=Math.min(low,(b+2*c)/3)
   }
   return [worst,sw,low]
 })
 console.log('共用相位。301 个滑块值、500 个随机表，最大误差、顺序违反、抽样最小加权胜率',gains)
 assert(gains[0]<1e-12&&gains[1]<1e-12&&gains[2]>=19/36-1e-12)
 let prior=await read('qFull')
 await click('[data-angle="6"]')
 assert.equal(await read('pOld'),'52.777778%')
 assert.notEqual(await read('qFull'),prior)
 await click('#allSame')
 assert.equal(await read('pOld'),'87.5%');assert.equal(await read('qFull'),'91.666667%')
 await click('#shuffleSign');await click('#shuffleAngle');await click('#balance')

 await click('[data-target="tail"]')
 await shot('tail')
 let result=await pg.evaluate(()=>scoresTail)
 console.log('末段样例',result,await read('dynP'),await read('statP'))
 assert.deepEqual(result,{fa:684,ha:1542,fb:818,hb:1193,rx:684,ry:817,given:33035})
 assert.equal(await read('statP'),'50%')
 assert.equal(await read('tailCrit'),'59.112818%')
 assert.equal(await read('dynP'),'≥ 99.999304%')
 await slide('tailP',50)
 assert.equal(await read('dynP'),'50%')
 await click('#tailEighty')
 assert.equal(await read('dynP'),'≥ 99.804687%')
 assert.equal(await read('statP'),'50%')
 await slide('tailA',100)
 assert.equal(await read('nWires'),'73,728 根')
 await slide('tailA',0);assert.equal(await read('statP'),'50%');assert.equal(await read('dynP'),'50%')
 await click('#tailSample');await slide('tailA',50);await click('#tailZero')
 assert((await read('tailLimit')).includes('86.02%'))
 await click('#tailChange');await click('#tailSample')

 await click('[data-target="equal"]')
 await shot('equal')
 assert.equal(await read('eqCost'),'40 个')
 assert.equal(await read('eqActual'),'99.914551%')
 assert.equal(await read('eqStatic'),'99.993896%')
 await click('#eqNoisy')
 assert.equal(await read('eqActual'),'73.64442%')
 assert.equal(await read('eqStatic'),'64.952495%')
 await click('#eqHalf')
 assert.equal(await read('eqActual'),'50%')
 assert.equal(await read('eqStatic'),'50%')
 await click('#eqEdge')
 assert.equal(await read('eqActual'),'50%')
 assert.equal(await read('eqStatic'),'75%')
 let cases=await pg.evaluate(()=>{
   let fail=0,total=0
   for(let r=2;r<=14;r++){
     let [a,b]=equalRates(r,0)
     if(a!==pct(1-r/2**r,6)||b!==pct(1-1/2**r,6))fail++
     for(let p=0;p<=50;p++){
       let [x,y]=equalRates(r,p)
       if(!x.includes('%')||!y.includes('%')||(r>2&&p<50&&x==='50%')||(p<50&&y==='50%'))fail++
       total++
     }
   }
   return [fail,total]
 })
 console.log('同宽全部滑块值，错误数与总数',cases)
 assert.deepEqual(cases,[0,663])
 await click('#eq14')
 await click('[data-target="joint"]')
 await shot('joint')
 assert.equal(await read('j00'),'37.5%')
 assert.equal(await read('j10'),'12.5%')
 assert.equal(await read('jointDiff'),'25%')
 assert.equal(await read('jR'),'62.727622%')
 assert.equal(await read('jS'),'63.259333%')
 assert.equal(await read('jRp'),'判别率极限 100%')
 assert.equal(await read('jSp'),'判别率极限 50%')
 await click('#jointNone')
 assert.equal(await read('jSp'),'判别率极限 75%')
 await click('#jointRoot')
 assert.equal(await read('jointDiff'),'50%')
 await click('#jointHalf')
 assert.equal(await read('jointRatio'),'1 / 2 倍')
 await click('#jointFew')
 await click('#jointFour')
 await click('#joint63')
 await click('#jointMid')
 await slide('jointP',.1)
 assert.equal(await read('jRp'),'判别率极限 100%')
 assert.equal(await read('jSp'),'判别率极限 50%')
 const gaps=await pg.evaluate(()=>{
  let worst=1
  for(let i=1;i<=400;i++){let [a,b]=jointRoots(i/1000);if(!(a>.5&&a<b&&b<1))throw Error('bad gap');worst=Math.min(worst,b-a)}
  return worst
 })
 console.log('两道分界 400 个正翻相率，最小间隔',gaps)
 await click('#joint63')
 await pg.setViewportSize({width:390,height:900})
 for(let id of ['switch','threshold','chain','copies','shared','tail','equal','joint']){
   await click('[data-target="'+id+'"]')
   let w=await pg.evaluate(()=>[document.documentElement.scrollWidth,innerWidth])
   assert.equal(...w)
   await shot('mobile-'+id)
 }
 console.log('移动宽度 390 八页无横向溢出。',errors.map(String))
 assert.equal(errors.length,0)
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})

