from pathlib import Path
import pymupdf as pdf,json,re,sys
c=Path(__file__).resolve().parent/'rebuild'
folder=c/'01-阅读'
metadata=json.loads((c/'headers.json').read_text('utf8'))
labels=metadata['labels']; tocs=metadata['tocs']
raw=c/'reader.raw.pdf'
index={row[0]:i for i,row in enumerate(labels)}
title='可达性如何限制相干性的可观测性？'
main=metadata['main']
def render(allpages):
    doc=pdf.open(raw)
    assert len(doc)==len(labels)
    maxpage=len(doc) if allpages else main
    name='正文与技术附录_合订本_ver1.0.pdf' if allpages else '可达性如何限制相干性的可观测性_ver1.0.pdf'
    toc=[row for row in tocs if row[-1]<=maxpage]
    if not allpages:
        toc=[[1,row[1],row[2]] for row in toc if row[0]==2]
    # Resolve named destinations into explicit internal pages. The short edition omits unavailable appendix links.
    internal=0;web=0;external=[]
    for i in range(maxpage):
        pg=doc[i]
        for link in pg.get_links():
            if link['kind']==pdf.LINK_NAMED:
                dest=index[link['nameddest']]
                if dest>=maxpage:
                    pg.delete_link(link)
                else:
                    doc.xref_set_key(link['xref'],'Dest',f'[{doc.page_xref(dest)} 0 R /Fit]')
                    internal+=1
            elif link['kind']==pdf.LINK_URI:
                assert link['uri'].startswith('https://'),link
                web+=1;external.append(link['uri'])
            else: raise RuntimeError(link)
    if maxpage<len(doc):
        doc.delete_pages(from_page=maxpage,to_page=len(doc)-1)
        # Chrome tagging describes the longer document. Do not leave a structure tree that lists removed pages.
        cat=doc.pdf_catalog()
        for k in ['StructTreeRoot','MarkInfo','Names','Dests','Outlines']:
            doc.xref_set_key(cat,k,'null')
    doc.set_metadata({**doc.metadata,'author':'Codex','title':title+('　正文与技术附录' if allpages else '　正文'),'subject':'可达终局、局部相干、公开相位、路线记忆与最优判别','keywords':'量子相干性,状态判别,分支与终局'})
    doc.set_toc(toc,collapse=1)
    doc.set_page_labels([{'startpage':index[id+'1'],'prefix':cn,'style':'D','firstpagenum':1} for id,cn in zip('mabcdefg',['','甲','乙','丙','丁','戊','己','庚']) if allpages or id=='m'])
    fp=folder/name
    doc.save(fp,garbage=4,deflate=True)
    doc.close()
    d=pdf.open(fp)
    assert len(d)==maxpage and len(d.get_toc())==len(toc)
    warn=[];links=0;foot=[]
    for i,page in enumerate(d):
        sec,t,g,j,_=labels[i]
        every=page.get_text()
        norm=lambda v:''.join(v.split()).replace('·','')
        if norm(t) not in norm(every):warn.append([sec,'title',t,every[:65]])
        if 'FORMULA' in every or 'MATH' in every or '�' in every or 'undefined' in every or '**' in every:warn.append([sec,'substitution'])
        if (str(j).zfill(2)+'/') not in norm(every[-78:]):warn.append([sec,'footer',every[-45:]])
        bw=page.rect.width;bh=page.rect.height
        for block in page.get_text('blocks'):
            x,y,a,b=block[:4]
            if not (-.5<=x<a<=bw+.5 and -.5<=y<b<=bh+.5):warn.append([sec,'box',block[:5]])
        for a in page.get_links():
            if a['kind']==pdf.LINK_GOTO:
                links+=1
                assert 0<=a['page']<maxpage
            elif a['kind']!=pdf.LINK_URI:warn.append([sec,'link',a['kind']])
        pix=page.get_pixmap(matrix=pdf.Matrix(.26,.26),alpha=False)
        assert pix.width>100 and min(pix.samples)<100
    print(name,len(d),'页，目录行',len(toc),'页内链接',links,'外部文献地址',len(set(external)),'字节',fp.stat().st_size,'待查',len(warn))
    if warn: print(warn[:5])
    assert internal==links,(internal,links)
    (c/('warnfull.json' if allpages else 'warnshort.json')).write_text(json.dumps(warn,ensure_ascii=False,indent=2),'utf8')
render(True)
render(False)
