# How can I verify a conclusion?

[Read the paper](../01-Read/Branches-and-Final-States_ver1.4.html) · [Find evidence by topic](Chapters.tsv) · [Statement-by-statement explanations](Statements.tsv) · [Lean types](Original/记录/Lean命题类型.txt) · [Unfolded definitions](Original/记录/定义展开.txt)

To see whether the reading can still change after a thousand steps, start with [the waiting example](../01-Read/Branches-and-Final-States_ver1.4.html#wait). Then read `Durable.Eventual`, `Durable.Safe`, and `Durable.Deadline` in [Stability](Original/Lean/Stability.lean). Finally, look at the step in [LogicBridge](Original/Lean/LogicBridge.lean) that adds self-loops at dead ends. What happens if we check only infinite continuations and overlook a path leading to a dead end? The first example in the [boundary tests](Original/内核/Counterexamples.lean) answers exactly this question.

Each question can be checked separately.

| What do you want to check? | Where to look |
| --- | --- |
| What does the formula read out, and does each input admit a legal run? | See `title_iff` in [Questions.lean](Original/Lean/Questions.lean). The assumptions are that every input admits a legal run and that final readings are given. |
| Can we still identify the branch on returning to the starting point? | In [Questions.lean](Original/Lean/Questions.lean), `endpoint_memory` verifies the counting argument on return. [Branches.lean](Original/Lean/Branches.lean) also gives a version with an action on labels. See [Appendix A](../01-Read/Branches-and-Final-States_ver1.4.html#label) for the proof using a continuous argument along a loop avoiding zero. |
| Can we distinguish the two outcomes even after different numbers of steps on each side? | [Records.lean](Original/Lean/Records.lean) checks the two sets of readings observable from now on. `LogicBridge.asynchronous_meeting` gives an example in which a synchronous comparison misses a common reading. |
| Given the flip counts, can we put the actions in order? | [Plan.lean](Original/Lean/Plan.lean) checks the balance conditions and then constructs a legal order. [Lengths.lean](Original/Lean/Lengths.lean) verifies the interval of possible step counts. The section on [shortest paths](../01-Read/Branches-and-Final-States_ver1.4.html#minflow) gives a pencil-and-paper derivation of the minimum cost. |
| Does some run give a particular answer? Do all runs agree? | [Matching.lean](Original/Lean/Matching.lean), [TimedMatching.lean](Original/Lean/TimedMatching.lean), and [MatchingBounds.lean](Original/Lean/MatchingBounds.lean) check specific wiring constructions. The complexity results also depend on the length of the explicit input, the size of the construction, and standard reductions. |
| Can we tell which instrument produced a single copy of the output state? | [Quantum.lean](Original/Lean/Quantum.lean) and [SingleShot.lean](Original/Lean/SingleShot.lean) check the specified finite matrices and the table of final measurement readings. The [trace-distance argument](../01-Read/Branches-and-Final-States_ver1.4.html#single) gives the upper bound when optimizing over all measurements. |
| When does a uniform contraction bound exist? | [Blocks.lean](Original/Lean/Blocks.lean) checks the tree of bad words and the recurrences for integer numerators and denominators. [Appendix G](../01-Read/Branches-and-Final-States_ver1.4.html#contraction) gives the operator and compactness arguments. [Choosing the next step from environmental records](../01-Read/Branches-and-Final-States_ver1.4.html#control) illustrates the role of the no-feedback assumption. |

[Show.lean](Original/内核/Show.lean) contains 50 `#print` commands and 52 `#check` commands. When unfolding the definitions of readings, continuations, scheduling, terminal states, and related notions, check the quantifiers before reading the proofs. [Counterexamples.lean](Original/内核/Counterexamples.lean) contains 18 anonymous examples. They test the definitions with counterexamples and concrete boundary cases, are compiled separately, and do not count toward the number of public declaration entries.

## Building the Lean files in an empty directory

The tested environment was Windows with Python 3.14.5 and the standard library of [Lean 4.27.0](https://github.com/leanprover/lean4/releases/tag/v4.27.0). Run all the PowerShell commands below from the `Original` subdirectory of `03-Proofs`. Keep the original Chinese file and directory names unchanged. If Lean is on your PATH, you can omit `--lean`. You can also set the `LEAN_EXE` environment variable. Compilation takes place in a temporary directory, and the results are printed to the terminal.

```powershell
python -B -X utf8 '.\核验.py' --lean 'C:\tools\lean-4.27.0-windows\bin\lean.exe' --lean-only --rounds 2
```

[Statements and axioms](Original/记录/命题与公理.txt) lists the SHA-256 digest of each file. The compilation flags are `--trust=0 -DwarningAsError=true`. Once the build finishes, a separate process imports the modules and prints the axiom dependencies of each declaration by name. The script also checks for proof placeholders, user-declared axioms, and dependencies on unapproved axioms.

| Group | Source files | Public declaration entries | Entries with no axiom dependencies |
| --- | ---: | ---: | ---: |
| Main text and appendices | 27 | 269 | 49 |
| Independent comparison | 1 | 10 | 2 |

Both groups define `Facts.join` and must be imported separately. The 279 entries contain 278 distinct fully qualified names, including auxiliary lemmas. The only axioms used by declarations with nonempty dependency lists are `propext`, `Classical.choice`, and `Quot.sound`. The actual types determine the scope of the formal proofs.

## How can another kernel check the proof terms?

The [independent replay script](Original/内核/独立重放.py) and [replay log](Original/记录/独立核验.txt) follow the [Lean external kernel](https://lean-lang.org/doc/reference/latest/External-Kernels/) approach. The exporter uses `Main.lean` and `Export.lean` from [lean4export](https://github.com/leanprover/lean4export/tree/590dec59d93ab6becdf16fdd8aee5abbb99cb856), with export format 3.1.0. The checker is [Nanoda 0.4.33](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). Obtain the toolchain, exporter, and external checker separately, using the commits linked above.

```powershell
cargo build --release --locked --manifest-path 'C:\tools\nanoda_lib\Cargo.toml' --bin nanoda_bin
python -B -X utf8 '.\内核\独立重放.py' --lean 'C:\tools\lean-4.27.0-windows\bin\lean.exe' --export-source 'C:\tools\lean4export' --nanoda 'C:\tools\nanoda_lib\target\release\nanoda_bin.exe'
```

The script checks the input digests, rebuilds both groups of files, and confirms that every target has a type and a proof term. An independent checker written in Rust then checks the terms. With the full toolchain, use the commands above. If the Lean extension modules are stored separately, specify their root directory with `--extra-path`. To retain the exported files, pass a directory that does not yet exist to `--save`.

Including the transitive dependencies required by each group, the checker examined 3,905 and 1,551 declarations, respectively. The two groups share dependencies. The log ends with a pair of control tests. First, the checker accepts two correct proofs. Next, the proof of `1 = 1` is attached to `2 = 2`. The checker should reject the mismatched proof. The `assertion failed` message on the last line of the log comes from this negative control. The independent kernel checks only the mathematical terms. Whether the original Chinese explanations match the research questions still requires reading them individually.

## Reproducing the network, readout, and quantum examples

The default checks include 25 Python programs. Graph matching uses NetworkX, version 3.7 in the tested environment. The two runs of the Python and Lean checks are documented in [Computational checks](Original/记录/计算核验.txt) and [Statements and axioms](Original/记录/命题与公理.txt), respectively. Omit `--python-only` to run the Lean checks first and then the computations in a single command.

```powershell
python -B -X utf8 '.\核验.py' --python-only --rounds 2
```

| Programs | Inputs checked | How the results are counted |
| --- | --- | --- |
| [logic_checks](Original/Python/logic_checks.py) · [adversarial](Original/Python/adversarial.py) | All binary readout maps on one to three states, with a further calculation extending to four states | 12,420 cases for one to three states and 4,206,724 including four states. Vertices are labeled. Empty rows and preexisting self-loops are counted separately according to the graph before self-loops are added. |
| [records](Original/Python/records.py) | Ternary observations and ordered pairs of states on one to three states | Of 124,998 cases, 4,632 were distinguishable with access to the full state but indistinguishable under the given observation. |
| [examples_audit](Original/Python/examples_audit.py) | Samples of complex roots, four- and seven-vertex graphs, affine dimension, quantum discrimination, local response tables, and noise on cycles with shared edges | Sampling checks only specific values. The proof that the reading stays constant uses both continuity and the condition that the path avoids zero. |
| [route_flow](Original/Python/route_flow.py) | Connected simple graphs on one to four vertices, with every choice of outlet, set of initially lit vertices, and target mask of sign changes | Of 80,868 cases, 18,457 targets were reachable. For 582 of these, the minimum step count strictly exceeded the number of edges whose signs changed. |
| [multiplicities](Original/Python/multiplicities.py) | 772 simple graphs, 603 graphs with parallel edges, and 60 random instances | 837,515 sets of flip counts corresponded to 473,727 pairs of initial states and reachable end states, including prefixes that had not yet halted. |
| [matching_check](Original/Python/matching_check.py) · [policies](Original/Python/policies.py) | With two members per group, 193 lists covered all three groups. The projected search visited 3,849,726 states in total. Requiring coverage of only the first two groups gave 207 lists. | The scheduling checks also included 242 lists with three members per group. The two sets together give 449 lists. The 193 must not be counted a second time. |
| [path_pins](Original/Python/path_pins.py) · [depth4](Original/Python/depth4.py) | At most one designated internal edge per path, and the matching algorithm under a height restriction | The first program checked 257,790 cases. The second checked 618,778, including 207 for each of the two matching constructions. |
| [bipartite](Original/Python/bipartite.py) · [Unspecified edges and cycles](Original/Python/留白与回路.py) | Counting terminal states in three layers, and partial targets | The first program checked 661 matrices. Of the 391,078 targets in the second, 14,863 admitted a static completion but were unreachable. |
| [coherence](Original/Python/coherence.py) · [observables](Original/Python/observables.py) | Visible subsets in the quantum case and projections in the classical case | 40,434 cases each. The quantum checks covered zero to three independent cycles. The figures for ten cycles were calculated directly from the formula. |
| [channels](Original/Python/channels.py) · [conditions](Original/Python/conditions.py) | Fixed operation sequences, environmental feedback, and phase models | The 4,182 pairs of deterministic maps and 780 short sequences of operations were checked separately. The feedback example retains a record of the coin outcome at each step. |
| [phase_noise](Original/Python/phase_noise.py) | 647 observed subsets across 44 graphs, each tested at five noise rates | 3,235 exact calculations, with 1,800 additional floating-point comparisons available as described below. |

Cases in different rows may overlap. Exhaustive enumeration of small graphs, random instances, and floating-point comparisons establish results only for the corresponding inputs. All programs and their outputs can be read in the proof index of the web edition.

### How can I reproduce the two additional checks?

The [numerical diagonalization log](Original/记录/数值对角化.txt) was obtained using NumPy 2.5.5. For each of 600 combinations of wiring and observed subset, the calculation compares the numerical eigenvalues of the matrix at three noise rates with the values derived from the probabilities of the cycle signs. The last digits of floating-point results may vary with the platform and the linear algebra library.

```powershell
python -B -X utf8 '.\Python\phase_noise.py' --numpy
```

The [log of counts for eight settings](Original/记录/八组计数.txt) uses [erven.py](Original/Python/erven.py) to compare the [published supplementary material](https://doi.org/10.1038/nphoton.2014.50) with [Table IV of the preprint](https://arxiv.org/pdf/1309.1379#page=11). By default the program uses the verified grouped counts. To reread all 64 cells by label, obtain the two PDF files and PyMuPDF separately. You may substitute other file names in the command. The program identifies the documents by their SHA-256 digests and stops if supplied with a version that does not match.

```powershell
python -B -X utf8 '.\Python\erven.py' '.\erven-publisher-supp.pdf' '.\erven-preprint.pdf'
```

The counts in all 64 cells agree between the two files. `E(table)` is recomputed from the counts, and `E(figure)` uses the values in the figure caption. `SE(model)` comes from first-order error propagation for independent Poisson counts. The script compares published statistics. The summary table alone cannot establish the reason for the discrepancy in the figure caption.
