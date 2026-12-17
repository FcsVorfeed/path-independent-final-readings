// 单张已知二次相位图的严格一阶矩上界，a=9/20。无外部依赖。
// 行号为 v 在高 b 位、u 在低 b 位的二元整数。内部字 s 的 L 在低位、R 在高位。
// 使用带断言的无符号整数向上取整。若某例超过乘法预算，程序明确停止。
use std::env;
use std::fs;
const SCALE:u64=1<<48;
const DEN:u64=160000;
const F:u64=6561;
const H:u64=14641;
fn read_graph(path:&str,b:usize)->Vec<usize>{
    let graph=fs::read_to_string(path).expect("read phase list");
    graph.lines().filter(|l|!l.starts_with('#') && !l.is_empty()).map(|l|{
        let mut p=l.split_whitespace().map(|w|w.parse::<usize>().expect("digit"));
        let u=p.next().unwrap();
        let v=p.next().unwrap();
        assert!(p.next().is_none() && u<(1<<b) && v<(1<<b));
        u+(v<<b)
    }).collect()
}
fn run(b:usize, graph:&[usize])->u64{
    let m=1<<b;
    let size=m*m;
    let mut a=vec![0u64;size];
    let mut w=a.clone();
    for v in 0..m{a[v*m]=SCALE;}
    // 每一步根据偏迹后的核约束更新已知左和与待定右和。
    for &d in graph.iter(){
        let dual=((d&(m-1))<<b) | (d>>b);
        for i in 0..size{
            let x=a[i];
            let y=a[i^d];
            assert!(x<=(1u64<<49) && y<=(1u64<<49));
            // z' = x + ceil((F*y-H*sign*x)/DEN)。分子非负地平移。
            let hit=((i&dual).count_ones()&1) as u64;
            // 600000000000000 是 DEN 的整数倍。最大中间分子小于 2^64。
            let diff=y*F+H*(600000000000000u64-hit*x);
            let up=(diff+DEN-1)/DEN;
            w[i]=(x+up)-H*(600000000000000/DEN);
        }
        std::mem::swap(&mut a,&mut w);
    }
    a[..m].iter().try_fold(0u64,|acc,&x|acc.checked_add(x)).expect("out of range")
}
fn main(){
    let args:Vec<String>=env::args().collect();
    let b:usize=args[1].parse().unwrap();
    assert!(b>0 && b<=13);
    for file in &args[2..]{
        let graph=read_graph(file,b);
        let result=run(b,&graph);
        assert!(result>=SCALE);
        println!("b={} n={} E[2^k] <= {}/{} approx {:.12} file={}",b,graph.len(),result,SCALE,result as f64/SCALE as f64,file);
    }
}