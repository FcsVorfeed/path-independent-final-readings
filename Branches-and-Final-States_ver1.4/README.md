# $F(x,\pi)=f(x)$?

**A thought experiment from P versus NP and the permutation of polynomial roots to quantum measurement**

*Branches and Final States* · English edition, ver1.4 · [中文原版](../分支与终局_ver1.4/README.md)

[Read the PDF](01-Read/Branches-and-Final-States_ver1.4.pdf) · [Offline reader and proofs](01-Read/Branches-and-Final-States_ver1.4.html) · [Word](02-Source/Branches-and-Final-States_ver1.4.docx) · [Markdown](02-Source/Branches-and-Final-States_ver1.4.md) · [Download both editions](https://github.com/FcsVorfeed/path-independent-final-readings/archive/refs/heads/main.zip)

> A system may never need to stop changing, yet some of its answers may become fixed forever.

Pages 1–32 of the PDF contain the complete main text. At the foot of each page, **Contents** takes you to the table of contents. The numbers after **See** link directly to the relevant derivations. The PDF sidebar has bookmarks for individual sections. Page numbers correspond to the Chinese edition throughout.

| Where would you like to start? | Main text | Derivations and checks |
| --- | --- | --- |
| [Who fills in the index that selects the branch?](01-Read/Branches-and-Final-States_ver1.4.html#cards) | 1–8 | [Permutation of roots](01-Read/Branches-and-Final-States_ver1.4.html#label) |
| [After a thousand steps, can we declare the reading fixed forever?](01-Read/Branches-and-Final-States_ver1.4.html#wait) | 9–16 | [Branches and readings](01-Read/Branches-and-Final-States_ver1.4.html#cases) |
| [Why is search still necessary if we know the halting time and final outlet value?](01-Read/Branches-and-Final-States_ver1.4.html#hardness) | 17–22 | [Runs and terminal states](01-Read/Branches-and-Final-States_ver1.4.html#static) · [Three-dimensional matching and step counts](01-Read/Branches-and-Final-States_ver1.4.html#teams) · [Designated edges and counting](01-Read/Branches-and-Final-States_ver1.4.html#negative) |
| [Two instruments report the same answer. What about the next measurement?](01-Read/Branches-and-Final-States_ver1.4.html#instruments) | 23–28 | [Unspecified edges, products, and cycles](01-Read/Branches-and-Final-States_ver1.4.html#holes) · [Quantum measurement and coherence](01-Read/Branches-and-Final-States_ver1.4.html#update) |
| [At which step does it reach zero?](01-Read/Branches-and-Final-States_ver1.4.html#finiteq) | 29–31 | [Infinitely many steps and finite evidence](01-Read/Branches-and-Final-States_ver1.4.html#contraction) |
| [What if all of spacetime works this way?](01-Read/Branches-and-Final-States_ver1.4.html#spacetime) | 32 | [Which ordering information can we forget?](01-Read/Branches-and-Final-States_ver1.4.html#event) |

[Verification and references](01-Read/Branches-and-Final-States_ver1.4.html#cases2) · [Contents](01-Read/Branches-and-Final-States_ver1.4.html#toc) · [How to reproduce the checks](03-Proofs/Verification.md) · [Chapter index](03-Proofs/Chapters.tsv) · [Statements in English](03-Proofs/Statements.tsv)

Download the HTML file and open it in a browser. It works offline on its own. The left sidebar lets you search by text, title, or page number. Select a formula to enlarge it and copy its TeX source. Select **Related lemmas and computations** to compare a section with the formal statements and programs it uses. The **Proof index** at the upper right lists all declarations, programs, and verification logs. External references require an internet connection.

The equations and tables in Word are editable. Pagination after editing depends on fonts and layout settings. Use the PDF for citations. The Markdown file uses relative paths to [nine illustrations](02-Source/Figures/). Keep the Figures directory alongside it when moving the file.

### A note on reproducibility

The offline reader provides English explanations, source comments, and verification output. Its proof index also accepts Chinese search terms. The name `UnspecifiedEdgesAndCycles.py` in the reader corresponds to [留白与回路.py](03-Proofs/Original/Python/留白与回路.py). For reproducibility, [Original](03-Proofs/Original/) preserves the exact source files, filenames, and logs used for the Chinese edition. Run the commands in the [verification guide](03-Proofs/Verification.md) from that directory. To check the English edition itself, run `sha256sum -c SHA256SUMS.txt` from this version directory using the [checksum list](SHA256SUMS.txt).
