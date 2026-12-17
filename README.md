# 分支与终局

**English edition · [Branches and Final States](Branches-and-Final-States_ver1.4/README.md)**　｜　[PDF](Branches-and-Final-States_ver1.4/01-Read/Branches-and-Final-States_ver1.4.pdf)　｜　[Markdown](Branches-and-Final-States_ver1.4/02-Source/Branches-and-Final-States_ver1.4.md)　｜　[Verification guide](Branches-and-Final-States_ver1.4/03-Proofs/Verification.md)

## $F(x,\pi)=f(x)$?

**从 P 与 NP 问题、多项式根的分支交换到量子测量的一次思想实验**

[阅读 PDF](分支与终局_ver1.4/01-阅读/分支与终局_ver1.4.pdf)　｜　[按问题选读](分支与终局_ver1.4/README.md)　｜　[下载整套材料](https://github.com/FcsVorfeed/path-independent-final-readings/archive/refs/heads/main.zip)

> **我们是否可以构造这样一种算法或演化规则？**
>
> 允许系统在运行过程中产生不同的分支，经历不同的状态，选择不同的路径，甚至拥有不同的内部终局。我们无须逐一追踪这些过程，却能够事先证明，它最终必然对某个问题给出确定的答案。

### 后续研究

**[可达终局的回路公式](可达终局的回路公式_ver1.0/README.md)**　·　ver1.0　·　中文 14 页

如果只让从初态真正能走到的终局参加量子叠加，原来的回路公式还成立吗？这篇续问从原书第 39、69、70 页出发，给出单圈的精确公式，并用两张网络说明为什么相同的回路读数可以对应不同的最优判别率。

[阅读研究 PDF](可达终局的回路公式_ver1.0/可达终局的回路公式_ver1.0.pdf)　｜　[Markdown 全文](可达终局的回路公式_ver1.0/可达终局的回路公式_ver1.0.md)　｜　[证明与复算](可达终局的回路公式_ver1.0/复算说明.md)

### 从哪里读起？

[中文第 1.4 版](分支与终局_ver1.4/) · [英文第 1.4 版](Branches-and-Final-States_ver1.4/) · 2026 年 12 月 17 日

中英文 PDF 的 92 页逐页对应。整套下载包含两种语言的阅读版、编辑稿和证明材料。

| PDF 页码 | 内容 |
| --- | --- |
| 1–32 | 正文。第 18 页用四条走法说明为什么内部终局不同，出口仍然相同。 |
| 33–87 | 附录 A 至 G，逐题给出推导与反例。 |
| 88–91 | 核验与参考文献。第 89 页说明哪些结论有 Lean 证明，哪些还需要纸笔推导。 |
| 92 | 全书目录，点击题目可跳到相应章节。 |

下载后，用浏览器打开 [离线网页](分支与终局_ver1.4/01-阅读/分支与终局_ver1.4.html)，可以搜索正文、放大公式、对照引理和程序。可编辑版本包括 [Word](分支与终局_ver1.4/02-编辑/分支与终局_ver1.4.docx) 和 [Markdown](分支与终局_ver1.4/02-编辑/分支与终局_ver1.4.md)。移动 Markdown 时请带上同级的 [图](分支与终局_ver1.4/02-编辑/图/) 目录。

### 怎样核对一个结论？

从[章节索引](分支与终局_ver1.4/03-证明/章节索引.tsv)按页码找到命题和程序，对照[命题中文释义](分支与终局_ver1.4/03-证明/命题中文释义.tsv)、[Lean 源码](分支与终局_ver1.4/03-证明/Lean/)与 [Python 程序](分支与终局_ver1.4/03-证明/Python/)。[核验说明](分支与终局_ver1.4/03-证明/核验说明.md)列出复算步骤、独立内核检查方法和[运行记录](分支与终局_ver1.4/03-证明/记录/)。

在 `分支与终局_ver1.4` 目录下运行 `sha256sum -c SHA256SUMS.txt`，即可按[校验清单](分支与终局_ver1.4/SHA256SUMS.txt)核对文件。
