"""额外复核 416 张五层网络。直接计算全部停机翻转向量，不作剪枝。"""
from path_pins import teams,product,permutations,Counter
T=Counter()
for q in (1,2):
    pool=list(product(range(q),repeat=3))
    for s in range(1 << len(pool)):
        catalogue=[t for i,t in enumerate(pool) if s>>i & 1]
        if any(len({t[j] for t in catalogue})!=q for j in (0,1)):
            continue
        ok=any(all((x,ys[x],zs[x]) in catalogue for x in range(q)) for ys in permutations(range(q)) for zs in permutations(range(q)))
        for keep in (False,True):
            graph,lights,pins,want=teams(q,catalogue,keep)
            results=graph.finals(lights)
            if any((p & pins)==want for p in results)!=ok:
                raise AssertionError((catalogue,keep,ok))
            T["boards"]+=1
            T["all_endings"]+=len(results)
            T["max_endings"]=max(T["max_endings"],len(results))
            T["subproblems"]+=len(graph.table)
            T["max_lamp_patterns"]=max(T["max_lamp_patterns"],len(graph.table))
            if T["boards"]%50==0:print(T,flush=True)
print("All unpruned",T)
