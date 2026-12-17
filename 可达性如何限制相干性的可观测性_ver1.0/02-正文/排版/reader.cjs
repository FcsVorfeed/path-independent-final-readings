const fs=require('node:fs'),p=require('node:path'),{pathToFileURL}=require('node:url')
const out=p.resolve(__dirname,'../..')
const temp=p.join(__dirname,'rebuild')
fs.mkdirSync(temp,{recursive:true})

const dst=p.join(temp,'01-阅读'),src=p.join(out,'02-正文')
fs.mkdirSync(dst,{recursive:true})
const md=require('markdown-it')({html:false,linkify:false,typographer:false})
const ka=p.dirname(require.resolve('katex/package.json'))
const katex=require(ka)
const {chromium}=require('playwright')
const ks=fs.readFileSync(p.join(ka,'dist/katex.min.css'),'utf8').replace(/url\(fonts\/(.*?\.woff2)\) format\("woff2"\)[^;}]+/g,(whole,name)=>'url(data:font/woff2;base64,'+fs.readFileSync(p.join(ka,'dist/fonts',name)).toString('base64')+') format("woff2")')
const css=fs.readFileSync(p.join(__dirname,'reader.css'),'utf8')
const permit=fs.readFileSync(p.join(ka,'LICENSE'),'utf8')
const name='可达性如何限制相干性的可观测性'
const full=fs.readdirSync(src).filter(a=>a.endsWith('.md'))
const groups=[
 ['m',name,'正文','问题与结论'],
 ['a','甲_','甲','顺序制备与观测阈值'],
 ['b','乙_','乙','逐步可逆与路线记录'],
 ['c','丙_','丙','可达集合与临界值'],
 ['d','丁_','丁','相位未知与输出份数'],
 ['e','戊_','戊','两轮共用相位'],
 ['f','己_','己','一盏灯与共同末段'],
 ['g','庚_','庚','同一观察区域的两种预测']
]
let N=0,labels=[],figures=[],tocs=[],index=[]
let mainLabels=['问题与结论','二十点接线','六门制备','合法路线的权重','八线信号','噪声交点','可见态公式','哪一边更强','两轮的取舍','十段放大','共用末段','两次消元','开放一半的线','两区各五十六根','两个四分之三','任意终局集的判据','不限相位的分界','五支路反转','从单段算信息量','门槛与稳健范围','千段嵌套观测','怎样测到相干性','顺序制备的记忆','历史数与最小维数','途中相位','路线记录的检验','程序保密时','需要几份输出','两份怎样取','实验能检验什么','研究脉络','文献与待解问题','核验指引']
let exactLinks=0
let nav='<aside><small>分支与终局　/　独立研究稿</small><strong>可达性如何限制<br>相干性的可观测性？</strong>'
let all=''
for(let [id,prefix,cn,title] of groups){
  let f=full.find(a=>a.startsWith(prefix))
  const parts=fs.readFileSync(p.join(src,f),'utf8').trim().replace(/\r\n/g,'\n').split(/\n---\s*\n/)
  console.log(f,parts.length)
  nav+='<details'+(id==='m'?' open':'')+'><summary>'+cn+'　'+title+'</summary>'
  tocs.push([1,id==='m'?name+'？　正文':'附录'+cn+'　'+title,labels.length+1])
  for(let [i,part] of parts.entries()){
    const h=part.trim().split('\n')[0].replace(/^#+\s*/,'').replaceAll('$','')
    const j=i+1,k=labels.length+1,sec=id+j
    tocs.push([2,(id==='m'?'':cn+' ')+j+'　'+(i===0?'开篇':h),k])
    labels.push([sec,h,id,j,title])
    const short=id==='m'?mainLabels[i]:i===0?'说明与范围':h
    nav+='<a href="#'+sec+'"><span>'+String(j).padStart(2,'0')+'</span>'+short+'</a>'
    let formulas=[]
    let raw=part.replace(/\$\$([\s\S]*?)\$\$|\$([^$\n]+?)\$/g,(_,block,inline)=>{
      let mid=formulas.length
      const tex=(block||inline).trim()
      try{formulas.push(katex.renderToString(tex,{throwOnError:true,displayMode:!!block,output:'html',strict:(code)=>['unicodeTextInMathMode','unknownSymbol'].includes(code)?'ignore':'error'}))}
      catch(e){throw Error(sec+' '+e.message+' '+tex)}
      N++
      return 'MATH'+mid+'END'
    })
    if(raw.includes('$'))throw Error(sec+' invalid dollar')
    raw=raw.replace(/([甲乙丙丁戊己庚]) ([0-9]{1,2})([–、][0-9]{1,2})?/g,(_,a,n,after)=>{
       let jump='abcdefg'['甲乙丙丁戊己庚'.indexOf(a)]+n
       exactLinks++
       return '['+a+' '+n+(after||'')+'](#'+jump+')'
    })
    let r=md.render(raw).replace(/MATH(\d+)END/g,(_,idx)=>formulas[idx])
    r=r.replace(/<a href="#/g,'<a class="jump" href="#')
    r=r.replace(/src="([^"]+\.svg)"/g,(_,file)=>{
      figures.push(file)
      return 'src="data:image/svg+xml;base64,'+fs.readFileSync(p.join(src,decodeURIComponent(file))).toString('base64')+'"'
    })
    if(r.includes('**')||/MATH\d+END/.test(r))console.error('formatting',sec,(r.match(/.{0,16}(?:\*\*|MATH\d+END).{0,16}/g)||[]).slice(0,8))
    let left=id==='m'?'分支与终局　/　独立研究稿':'技术附录'+cn+'　/　'+title
    all+='<article class="'+id+'" id="'+sec+'"><header><b>'+left+'</b><span class="lab">'+(id==='m'?mainLabels[i]:cn+' · '+String(j).padStart(2,'0'))+'</span></header><main>'+r+'</main><footer><a href="#m1">'+name+'？　·　ver1.0</a><span>'+(id==='m'?'正文':cn)+'　<b>'+String(j).padStart(2,'0')+'</b>　/　'+parts.length+'</span></footer></article>\n'
  }
  nav+='</details>'
}
nav+='</aside>'
console.log('pages',labels.length,'math',N,'figures',figures.length,'internal links',exactLinks)
fs.writeFileSync(p.join(temp,'headers.json'),JSON.stringify({labels,tocs,N,main:mainLabels.length},null,2))
const scripts='<script>const refs=[...document.querySelectorAll("aside a")],obs=new IntersectionObserver(items=>{for(const item of items)if(item.isIntersecting){let a=refs.find(l=>l.hash==="#"+item.target.id);if(a){refs.forEach(x=>x.classList.remove("current"));a.classList.add("current");if(innerWidth>1299){a.closest("details").open=true;const r=a.getBoundingClientRect();if(r.top<45||r.bottom>innerHeight-40)document.querySelector("aside").scrollTop+=r.top-innerHeight/2}}}},{rootMargin:"-10% 0px -75% 0px"});document.querySelectorAll("article").forEach(x=>obs.observe(x));</script>'
const html='<!doctype html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="color-scheme" content="light"><title>'+name+'？ · 全文与证明</title><!-- KaTeX '+permit+' --><style>'+ks+'\n'+css+'\n</style></head><body>'+nav+all+scripts+'</body></html>'
const file=p.join(dst,'全文与证明_ver1.0.html')
fs.writeFileSync(file,html)
if(process.argv.includes('--quick'))process.exit(0)

;(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_EXE||undefined,headless:true})
 try{
 const pg=await browser.newPage({viewport:{width:1410,height:1290},offline:true})
 pg.on('requestfailed',r=>console.log('asset failure',r.url().slice(0,90)))
 pg.on('pageerror',e=>console.log('js error',e.toString()))
 await pg.emulateMedia({media:'print'})
 await pg.goto(pathToFileURL(file).href)
 await pg.evaluate(async()=>{await document.fonts.ready})
 const stats=await pg.evaluate(()=>{
  if(document.images.length!=11||[...document.images].some(x=>x.naturalWidth===0))throw Error('image')
  let fmt='',arr=[],overs=[],empty=[]
  for(let a of document.querySelectorAll('a[href^="#"]'))if(!document.getElementById(a.hash.slice(1)))empty.push(a.hash)
  for(let el of document.querySelectorAll('article')){
   const main=el.querySelector('main'), rect=x=>x.getBoundingClientRect()
   const id=el.id, avail=rect(el.querySelector('footer')).top-rect(main).top-13, r0=rect(main)
   let size=17.3,line=1.805
   function fit(){
     main.style.fontSize=size.toFixed(1)+'px'
     main.style.lineHeight=line.toFixed(3)
     return rect(main).height<=avail-5
   }
   for(;size>13.0;size-=.1){
    if(fit())break
    line=Math.max(1.51,line-.0095)
   }
   for(let d of main.querySelectorAll('.katex-display')){
     const base=d.querySelector('.base')
     if(!base)continue
     let scale=1.05
     let width=()=>Math.max(...[...d.querySelectorAll(':scope>.katex>.katex-html>.base')].map(k=>rect(k).width),rect(base).width)
     while(width()>rect(d).width && scale>.78){scale-=.02;d.style.fontSize=scale.toFixed(3)+'em'}
     if(scale<1.049)fmt+='#'+id+' .katex-display:nth-of-type('+([...d.parentNode.children].filter(item=>item.tagName===d.tagName).indexOf(d)+1)+'){font-size:'+scale.toFixed(3)+'em}\n'
   }
   let children=[...main.querySelectorAll('p,li,table,.katex,.katex-display>.katex,.katex-display>.katex>.katex-html>.base,td,code,img')]
   let bad=children.filter(x=>rect(x).right-r0.right>2 || r0.left-rect(x).left>2)
   if(bad.length)overs.push([id,...bad.slice(0,3).map(x=>[x.textContent.slice(0,42),Math.round(rect(x).right-r0.right)])])
   fmt+='#'+id+' main{font-size:'+size.toFixed(1)+'px;line-height:'+line.toFixed(3)+'}\n'
   arr.push([id,+size.toFixed(1),Math.round(avail-rect(main).height)])
  }
  return {arr,fmt,overs,empty}
 })
 fs.writeFileSync(p.join(temp,'layout.json'),JSON.stringify(stats,null,2))
 console.log('tight',JSON.stringify(stats.arr.filter(x=>x[1]<14.7||x[2]<0)),'loose',JSON.stringify(stats.arr.filter(x=>x[2]>220)))
 console.log('overflow',JSON.stringify(stats.overs),'links',stats.empty)
 // Keep the reading layout reflowable. Print-only font settings reproduce the submitted PDF.
 fs.writeFileSync(file,html.replace('</style>','@media print{'+stats.fmt+'}</style>'))
 if(process.argv.includes('--layout'))return
 await pg.pdf({path:p.join(temp,'reader.raw.pdf'),preferCSSPageSize:true,printBackground:true,tagged:true,outline:true})
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})

