const {chromium}=require('playwright')
const assert=require('node:assert/strict'),fs=require('node:fs'),p=require('node:path'),{pathToFileURL}=require('node:url')
const temp=p.join(__dirname,'rebuild')
fs.mkdirSync(temp,{recursive:true})
const path=p.resolve(process.argv.includes('--original')?p.join(__dirname,'../..'):temp,'01-阅读/全文与证明_ver1.0.html')
;(async()=>{
 const browser=await chromium.launch({executablePath:process.env.BROWSER_EXE||undefined,headless:true})
 try{
 const pg=await browser.newPage({viewport:{width:1440,height:1060},offline:true})
 let errors=[]
 pg.on('pageerror',e=>{console.log('error',e);errors.push(e)})
 pg.on('requestfailed',r=>errors.push(r.url().slice(0,100)))
 await pg.goto(pathToFileURL(path).href)
 await pg.evaluate(async()=>{await document.fonts.ready})
 const shot=async id=>pg.screenshot({path:p.join(temp,id+'.png')})
 await shot('web')
 await pg.locator('aside a[href="#m21"]').click()
 await pg.locator('#m21 .jump[href="#a22"]').first().click()
 assert.equal(new URL(pg.url()).hash,'#a22')
 await shot('web-jump')
 for(let width of [1440,1120,830,740,420,370,340]){
    await pg.setViewportSize({width,height:960})
    let report=await pg.evaluate(()=>{
      const r={span:document.documentElement.scrollWidth-innerWidth,errors:[]}
      for(let v of document.querySelectorAll('article main')){
         if(v.scrollWidth>v.offsetWidth+2)r.errors.push([v.parentElement.id,v.scrollWidth-v.offsetWidth])
      }
      return r
    })
    console.log(width,JSON.stringify(report).slice(0,500))
    assert.equal(report.span,0);assert.deepEqual(report.errors,[])
    if(width===370){await pg.evaluate(()=>document.getElementById('a20').scrollIntoView());await shot('web-mobile')}
 }
 console.log('links',await pg.locator('main a.jump').count(),'errors',errors)
 assert.equal(errors.length,0)
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})

