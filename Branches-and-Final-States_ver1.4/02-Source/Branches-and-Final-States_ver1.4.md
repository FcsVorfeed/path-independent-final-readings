# $F(x,\pi)=f(x)$?

A thought experiment from P versus NP and the permutation of polynomial roots to quantum measurement

The idea first arose from two questions that seemed to have no direct connection.

One was the P versus NP problem in computer science. The other concerned the way the roots of a polynomial can exchange branches as a parameter varies.

From there I made a somewhat speculative leap.

**Could we devise an algorithm or a rule of evolution with the following property?**

As the system runs, it may branch, pass through different states, take different paths, and even reach different internal terminal states. Yet without tracing each of these processes individually, we can prove in advance that the system must ultimately give a definite answer to a particular question.

If $x$ denotes the initial input and $\pi$ the path along which the system evolves, can we construct a rule satisfying the following relation?

$$
\forall \pi\in\mathcal P(x),\qquad F(x,\pi)=f(x)
$$

Further, if such a rule could solve complex computational problems efficiently, might it have a deeper connection to P versus NP?

If we extend this idea to physical systems, might the emergence of a definite outcome in quantum measurement, the collapse of the wave function, and the formation of facts in physical spacetime share a similar mathematical structure?

There is an even stranger possibility.

**A system may never need to stop changing, yet some of its answers may become fixed forever.**

## $F(x,\pi)=f(x)$

| Symbol | Meaning |
| --- | --- |
| $x$ | The initial input to the system |
| $\pi$ | One complete legal path along which the system evolves |
| $F(x,\pi)$ | The final reading of interest when the system follows this path |
| $f(x)$ | The target answer, determined solely by the initial input |

For input $x$, denote the set of all complete legal runs by $\mathcal P(x)$. We can now write the preceding formula more explicitly as

$$
\forall x,\quad \forall\pi\in\mathcal P(x),\quad F(x,\pi)=f(x)
$$

Every input must admit a legal run, and every complete run must yield a final reading. If the system keeps changing, we require the reading to remain constant from some point onward.

**The variable $\pi$ representing the course of the process appears on the left of the equality and disappears on the right.**

The process may undergo a great many changes. Branches may form, exchange places, and recombine, even giving rise to entirely different internal states.

Yet for the question we care about, we can ultimately eliminate the path variable.

For example, in the sign network we construct, both inlets have value $-1$. Choose four different runs and record the outlet value when each halts.

$$
\begin{aligned}
F(x,\pi_1)&=+1\\
F(x,\pi_2)&=+1\\
F(x,\pi_3)&=+1\\
F(x,\pi_4)&=+1
\end{aligned}
$$

Some paths take just one step, others three or five. There are even two paths for which the signs on every internal edge are opposite at termination. They still satisfy

$$
F(x,\pi)=f(x)=+1
$$

## What does this idea have to do with $\mathrm P=\mathrm{NP}$?

**There is a connection, and it leads to a very precise question in computer science.**

Consider a problem with input $x$. Let $L$ be the set of all inputs for which the answer is “yes.” For a problem in NP, we can write

$$
x\in L\quad\Longleftrightarrow\quad \exists w,\quad V(x,w)=1
$$

If the answer is “yes,” some candidate solution $w$ passes verification. If the answer is “no,” no such candidate exists. The length of $w$ must be bounded by a polynomial in the input length, and the verifier $V$ must complete its check in polynomial time.

Following our earlier intuition, we would like to try a different construction.

$$
\forall\pi\in\mathcal P(x),\quad F(x,\pi)=\mathbf 1_L(x)
$$

We want rules under which every legal execution path correctly decides whether the original problem instance has a solution. If a solution exists, every path outputs $1$. Otherwise, every path outputs $0$.

There is an intriguing shift in quantifiers here.

$$
\exists\quad\longrightarrow\quad\forall
$$

We go from “some candidate solution passes verification” to “every legal path gives the correct answer.”

The two quantifiers range over different objects. We still have to construct the new rule and prove that it works for every input.

Suppose we could do this with a uniform rule for an NP-complete problem such as Boolean satisfiability. Suppose also that the total time for construction, initialization, deterministic path selection, execution, detection of termination, and readout were bounded by a polynomial in the original input length. Following a single path according to a fixed rule would then suffice. This would imply

$$
\mathrm P=\mathrm{NP}
$$

We have yet to obtain such a general algorithm. So far we have proved that certain specific systems have path-independent final readings.

## Who fills in the index that selects the branch?

> Could we try to define the very act of “making an outcome definite,” as in the collapse of the wave function, as a basic mathematical operation and lay down axioms for it?

When I first thought of this question, I had a very simple action in mind. Three cards lie face down on a table. I reach out and turn one over. That card becomes the outcome of this trial.

What if we wrote both “there are several possibilities” and “one of them becomes the outcome” as mathematical operations?

For now, let $\mathfrak R$ denote the rule that generates the branches. Given an input $x$, it produces three indexed candidate states.

$$
\mathfrak R(x)=\mathcal S=\{s_1,s_2,s_3\}
$$

Let $\mathfrak F_k$ denote the operation of picking out one branch. The $F$ in the title simply reads off the answer. Here the indexed operation $\mathfrak F_k$ makes the selection.

$$
\mathfrak F_k(\mathcal S)=s_k
$$

If someone fills in $2$ as the index, we can of course pick out the second branch. But that leaves precisely the question I set out to explain. **Why was $2$ entered this time?**

This time I would like to leave the index blank for now.

Suppose the three cards bear the numbers $2,4,6$ on their faces. Ask “Is the number on the chosen card even?” We can answer without touching the cards. Change the question to “Which number did we turn up?” Now we have to know which card was chosen.

**For the first question we can eliminate the path variable. For the second we still need the index.**

We can wait until the person who chose the card has left and ask a third question. A year has passed, and the three cards are back in their original positions on the table. Where exactly is the outcome of that choice stored?

## How does a definite outcome emerge from several possibilities?

Suppose there are three possible branches.

$$
\mathcal S=\{s_1,s_2,s_3\}
$$

Let us write down the operation that selects the second branch on this occasion.

$$
\mathcal S\xrightarrow{\mathfrak L}s_2
$$

We need to explain why $s_2$ was ultimately singled out, what rule governed that act of selection, and what happened to the other branches.

What if we ask “Is the number on this card even?” Let $a$ stand for “yes.”

$$
\begin{aligned}
F(s_1)&=a\\
F(s_2)&=a\\
F(s_3)&=a
\end{aligned}
$$

Even if all three branches persist, they give the same answer to a particular question.

This means we can determine a reading without having to establish which branch was selected.

| Concept | Mathematical or physical meaning |
|---|---|
| Branch selection | Choosing one of several possible branches |
| Unique outcome | Different paths of evolution give the same answer |
| State convergence | The system gradually approaches a state or a set of states |
| Fixed reading | The system may still change, but the reading retains its current value along every legal continuation |

**We can now distinguish “only one answer remains” from “only one history remains.”**

**Can we formulate the generation, evolution, interchange, and selection of possibilities, and the very act by which they acquire definiteness, as mathematical rules that we can define independently, compose, reason with, and compute with?**

> Here $F(s_i)$ reads off the answer for candidate $i$. We are given $s_2$ and still have to explain how the index arose.

## When both roots change places, what stays put?

Suppose we track two square roots simultaneously, allowing them to be equal or opposite initially.

$$
u^2=v^2=w
$$

For now, let $w$ avoid the origin throughout.

As $w$ moves around the origin, each of the two roots may switch branches.

But let us construct a new quantity.

$$
\boxed{Q=\frac vu}
$$

Its only possible values are $+1$ and $-1$.

However many times the parameter winds around the origin, this quantity remains constant as long as the two roots vary continuously along the same path avoiding the origin.

Along the unit circle, set $w=e^{i\theta}$. Take $u=e^{i\theta/2}$ and $v=-e^{i\theta/2}$.

| Parameter path | Root $u$ | Root $v$ | Ratio $v/u$ |
| --- | --- | --- | --- |
| No movement | $+1$ | $-1$ | $-1$ |
| One turn around the origin | $-1$ | $+1$ | $-1$ |
| Two turns around the origin | $+1$ | $-1$ | $-1$ |

How can we be certain the ratio stays constant all along the path? It is continuous and can take only two separated values. To pass from one to the other it would have to take a third value along the way.

This leads to a curious situation.

**We can be completely unaware of which root is which in the end, yet know exactly how they are related.**

## Permutations of roots and memory

Consider the equation

$$
z^n=w
$$

Suppose we require a device to track a root continuously and still identify the branch it has tracked when the parameter returns to its starting point after arbitrarily many turns.

Take $n\ge 1$. The base point is nonzero, the entire path avoids zero, and the initial root is known. The device may use the path en route, but on returning to the same base point it must answer from memory alone. It is deterministic.

![Take $n=3$. With each counterclockwise turn back to $w=1$, the circle and the square both advance one position.](Figures/01-Branches.svg)

Let $M$ be the set of memory states the device can distinguish at the base point. The device must satisfy

$$
\boxed{|M|\geq n}
$$

This lower bound on the number of distinct internal memory states means that the device needs at least

$$
\lceil\log_2 n\rceil
$$

bits of memory.

Consider paths along which the parameter makes $0,1,\ldots,n-1$ turns, respectively. Each counterclockwise turn multiplies the continuously tracked root by $e^{2\pi i/n}$. This gives $n$ distinct answers at the same base point. If two paths leave the same memory, how can the device tell them apart?

The bound is attainable. Lean has verified the combinatorial proof of the label transformation and the memory lower bound.

Each time a loop is completed, update the label by the permutation it induces. We can forget the number of turns but must remember the current branch. We count only the memory needed to store the label. Measuring the winding number is a separate matter.

Let us return to the original question, assuming $n\ge2$ and allowing arbitrary windings.

- Fixing one branch requires some additional marker, memory, or selection mechanism.
- Fixing a relation among branches can leave all the branches free to keep changing.

## How far can we go in making “fixing” a mathematical operation?

Let us turn over a card again. This time the faces bear the numbers $2,3,6$ and the backs are identical. Someone chooses a card and puts it in an envelope. A first slip of paper arrives with just one word on it, “even.”

The envelope could now contain $2$ or $6$. A second slip says “divisible by three.” Only when we put the two slips together does $6$ become the sole remaining answer.

Denote the operation by $\mathfrak L$. Let us first give it a meaning we can actually compute. Given a candidate set $S$, a question $Q$, and an answer $a$ already obtained, retain the candidates that give this answer.

$$
\mathfrak L_{Q=a}(S)=\{s\in S\mid Q(s)=a\}
$$

| Records in hand | Possible cards |
| --- | --- |
| No slip received | $2,3,6$ |
| Only “even” | $2,6$ |
| Only “divisible by three” | $3,6$ |
| Both | $6$ |

We can apply this operation repeatedly. As long as both slips truthfully describe the same choice, the order of arrival makes no difference. Rereading the same slip does not shrink the set any further. If the two messages contradict each other, the result is the empty set, telling us to recheck the records or the range of candidates.

### Did the card become a six only when the second slip arrived?

The envelope had long since been sealed. What changed when the second slip arrived was which possibilities we could rule out.

**This rule tells us what to do once we know the outcome. Someone must first give us the value $a$.** There is a strong assumption here. The card has already been chosen, and reading the slips does not alter it. We must check separately whether this assumption carries over to quantum measurement.

## When does a machine that never halts turn in its answer?

Let us now build the choice itself into the rule. Give the machine a blank tape with two write-once cells and a counter that increments once a second. The input $x$ can be $0$ or $1$. The machine proceeds as follows.

1. In the first second, freely choose a bit $b$ and write it in the left cell.
2. During the next second, if $x=0$, copy the left cell into the right. If $x=1$, write the opposite bit in the right cell.
3. From then on, leave both cells unchanged and let the counter run forever.

This time the input is $x=1$. Write $\square$ for a cell that is still blank.

| Elapsed time | First run | Second run |
| --- | --- | --- |
| Start | $\square\ \square$ | $\square\ \square$ |
| One second | $0\ \square$ | $1\ \square$ |
| Two seconds | $0\ 1$ | $1\ 0$ |
| One year | $0\ 1$ | $1\ 0$ |

Ask “What bit will the left cell ultimately contain?” Initially either answer is possible. If the machine writes $0$ in the first second, every legal continuation of that history can yield only $0$ from that moment on. If it writes $1$, the other history preserves the other answer just as firmly.

Now ask “Will the two cells differ once both are filled?” Let $1$ mean different and $0$ mean equal. For both inputs and every run, we have

$$
F(x,\pi)=x
$$

**We can compute the relation between the cells before the machine starts. The machine writes the left bit in the first second. Only at the two-second mark do we have a pair of digits to compare.** We can now say separately what becomes definite at each of these three times.

“Freely choose” leaves two legal successors. The rule specifies when the choice occurs and how to preserve its outcome. It still leaves open what mechanism makes the machine write $0$ on this occasion.

## After a thousand steps, can we declare the reading fixed forever?

If all we know is that the reading eventually stabilizes on every path, can we announce during a run that the answer is fixed?

![At $A$ we can wait forever or go to $B$ at any time. Once at $B$ we must go to $C$ on the next step. We then stay at $C$.](Figures/03-Waiting.svg)

The machine starts at $A$. At $A$ we read $0$, at $B$ we read $1$, and at $C$ we read $0$ again.

- If we stay at $A$ forever, we never see a single $1$.
- If we ever leave $A$, the one step at $B$ is the only time we read $1$. Thereafter we always read $0$.

The final answer on every complete history is $0$. Now focus on the history that stays at $A$ forever.

**The reading has never changed since the first step. Yet at no finite time in this history can we guarantee that it will stay the same on the next step.**

We can go to $B$ after waiting a thousand steps, or go to $B$ after waiting a hundred million. Only when we actually reach $C$ do all legal continuations give us that guarantee.

Denote the portion of the path already traversed by $\sigma$. Write $\sigma\preceq\pi$ to mean that the complete history $\pi$ begins with this prefix. Collect the final answers from all continuations.

$$
A_x(\sigma)=\{F(x,\pi)\mid \sigma\preceq\pi\}
$$

As the prefix grows, the set of legal continuations can only shrink or stay the same. If $\sigma\preceq\tau$, then $A_x(\tau)\subseteq A_x(\sigma)$.

The equality in the title requires $A_x(\varnothing)=\{f(x)\}$. Even before the first step, only one final answer is possible. For the left tape cell, the set shrinks from $\{0,1\}$ to $\{b\}$. Here, starting at $A$, the set of final answers is just $\{0\}$, yet the $0$ now on display can still change.

> Consider only extendible prefixes. Here $\pi$ ranges over the complete legal histories for input $x$ beginning with the given prefix. Each must yield a final reading.

## When does an answer become a fact?

Fix a set of rules of evolution. Let $s$ denote the complete present state, including any memory needed to choose paths later. Write $s\leadsto u$ if we can get from $s$ to $u$ in finitely many steps. We allow zero steps, so the present moment counts too.

Choose a question $Q$ whose answer we can read in every state. Collect all the readings that can occur from now on.

$$
V_Q(s)=\{Q(u)\mid s\leadsto u\}
$$

For the system starting in its current state $s$, this set gives all the possible answers to question $Q$ across all allowed futures.

If the set has only one element left, we regard the question as settled.

We can therefore try to define what it means for a “fact” to hold by

$$
\boxed{
\operatorname{Fact}_Q(s)
\iff
\forall s'\in\operatorname{Reach}(s),\
Q(s')=Q(s)
}
$$

In other words, however the system evolves from its present state, the answer to question $Q$ will never change again.

The system may never halt, and other questions may still have no definite answer.

| Current state | Possible final answers | Readings possible from now on |
| --- | --- | --- |
| $A$ | $\{0\}$ | $\{0,1\}$ |
| $B$ | $\{0\}$ | $\{0,1\}$ |
| $C$ | $\{0\}$ | $\{0\}$ |

When the final answer is the stable value of this same reading and the prefix ends at $s$, we have $A_x(\sigma)\subseteq V_Q(s)$. Every stable value must actually occur. The converse fails. The $1$ that flashed by once never became a final answer.

If all we see is a $0$ on the display, how can we tell whether we are still at $A$ or have already reached $C$?

## Can we verify today that something will hold forever?

Suppose someone hands us a set of states $K$ and claims that the machine can move only within it from now on. We check three things.

1. The current state belongs to $K$.
2. From any state in $K$, every allowed step leads to a state still in $K$.
3. All states in $K$ give the same answer to question $Q$.

If these checks pass, induction along any history shows that the answer can never change again. Conversely, if the answer is already fixed, taking $K$ to be the set of all states reachable from now on necessarily satisfies all three conditions.

On an explicitly listed finite state graph, a single search from the current state along all allowed transitions suffices. If all we have is a short program, expanding it may yield an enormous or even infinite number of states. The criterion still holds, but the search may never halt.

Now prepend the portion of the path already traversed. We can thus prove that

$$
s\leadsto t
\quad\Longrightarrow\quad
V_Q(t)\subseteq V_Q(s).
$$

Under fixed rules, the set of answers that can still occur in the future can only shrink or stay the same.

Indeed, every state still reachable from $t$ is also reachable from $s$. What we are using here is the transitivity of reachability.

A question with only one remaining answer will continue to have that same answer alone. As long as the rules stay fixed, we keep track of the full state, and we ask the same set of questions, established facts cannot be lost.

> For the tape, once the left cell has been written, take all tape and clock states reachable from that moment on. This set may be infinite. If we read only the left cell, all three checks still pass.

## The reading eventually stabilizes along every history, yet we may be unable to declare it fixed

Fix the initial state and target reading $y$. The graph has $N$ reachable states. Add self-loops at dead ends. A run may traverse the same cycle forever, with no obligation to leave it eventually.

> **All legal evolutions of a finite-state system eventually stabilize at the same reading if and only if every state on every reachable cycle has that reading.**

If a path gives a wrong reading infinitely often, some vertex with a wrong reading must recur in the finite graph and hence lie on a cycle. Conversely, traversing such a cycle repeatedly yields a wrong reading infinitely often.

Can we ensure that every path eventually reaches a state at which we can safely announce the answer?

For each reachable cycle, also check every vertex reachable from that cycle. **We have this guarantee precisely when all these vertices, too, give the reading $y$.**

If a wrong reading is still possible downstream of a cycle, the path that keeps circling can never offer such a guarantee. Otherwise, some state must recur among the first $N+1$ states, with its first occurrence at index $N-1$ at the latest. From that point on, all continuations are covered. A chain whose first $N-1$ vertices give wrong readings and whose last vertex gives the right reading and has a self-loop attains the bound.

Let us express the two questions as formulas. Here $s_t^\pi$ is the state at step $t$.

$$
\begin{aligned}
&\forall\pi\ \exists T_\pi\ \forall t\ge T_\pi,\quad Q(s_t^\pi)=y\\
&\exists T\ \forall\pi\ \forall t\ge T,\quad Q(s_t^\pi)=y
\end{aligned}
$$

The first line allows each history its own stabilization time. The second gives a uniform deadline. Only the first holds in the waiting graph. We can also require that every path reach a state guaranteeing the reading $y$ from then on, as follows.

$$
\forall\pi\ \exists T_\pi\ \forall u,\qquad
s^\pi_{T_\pi}\leadsto u\ \Longrightarrow\ Q(u)=y.
$$

In the finite-state system above, the third line is equivalent to the second. We can take $N-1$ as the uniform deadline.

## As time passes, do more and more relations become definite?

But does each step forward in time necessarily add a fact?

> **If we may ask any yes-or-no question about the complete state of the system, a transition settles some previously unsettled question for good if and only if the original rules preclude a return to the state from which that transition began.**

Suppose we move from $s$ to $t$. Try asking the following question.

> Is the system now in state $s$?

If we can no longer return to $s$, the only possible answer from now on is “no.”

In the case of no return, the answer is “yes” at the starting state $s$ and already “no” on reaching $t$, so it was not fixed at the start. If we can return from $t$, the same future states are reachable at both ends and no new question becomes settled along the way. A newly settled question need not be the one that interests us.

In other words, under these definitions, **there is a precise mathematical connection between the emergence of new facts and the impossibility of return.**

**When we can ask about the full state, check whether the system can return. When we can ask only about instrument readings, check whether the set of readings observable from now on has strictly shrunk.**

Let $h$ denote what we can read. If we may ask any yes-or-no question about it, some new question becomes settled precisely when $V_h(t)\subsetneq V_h(s)$. Once a possible reading drops out, ask “Is this the reading now?” From now on the answer can only be “no.”

Conversely, if the sets of observable readings are identical at both ends, any question already settled at the later state could only have had that same answer at the earlier one.

The impossibility of return here is strictly relative to the given transition rules. We cannot yet equate it directly with the irreversibility of time in the physical world.

## A counterexample in which an invertible system still produces new facts

Consider a very simple system.

$$
x_{t+1}=x_t+1,\qquad x_t\in\mathbb Z
$$

Its evolution is fully reversible in the sense that it has the inverse

$$
x_t=x_{t+1}-1.
$$

Yet if the system is allowed to evolve only forward under the original rule, it can never return to an earlier integer.

Suppose we add one to an integer every second. We start at $7$ and reach $8$ a second later. Ask “Is the current number equal to $7$?” At $7$ the immediate answer is “yes,” but one step later we must answer “no.” Once we reach $8$, the answer is fixed at “no” forever. We have gained a definite fact.

**This system, with a perfectly well-defined inverse, produces a new definite fact at every step.**

More curiously, if we allow the observer to see only the parity of the integer,

$$
Q(x)=x\bmod 2,
$$

then, however long the system runs, the set of possible future readings is always

$$
V_Q(x)=\{0,1\}.
$$

No yes-or-no question about this reading ever becomes newly settled.

Here we can ask yes-or-no questions about the current parity. If we can also see a clock or remember how many steps we have taken since the start, we must include that information in the reading as well.

This means that what we called an “increase in facts” depends on at least two further conditions.

- Under what rules may the system evolve?
- What questions may the observer ask?

How this relates to physical irreversibility, increasing entropy, and quantum measurement still requires explanation.

## What must two different choices leave behind to remain permanently distinguishable?

Return to the machine that writes on a two-cell tape. Suppose we hide the tape and show only the counter. Whether the left cell holds $0$ or $1$ still makes a difference inside the machine, but can an observer tell from identical sequences of times?

Suppose two evolutions of the system have reached distinct states $s,t$. Let $h$ be the information the observer can read, and let $V_h$ collect all readings possible from the present moment onward for a given state.

If we may ask any yes-or-no question about the reading, a question that permanently distinguishes the two outcomes exists if and only if

$$
\boxed{V_h(s)\cap V_h(t)=\varnothing}
$$

If we can observe the complete state, the condition simplifies further. The two branches can no longer reach any common complete state.

Why must we rule out even the same reading at two different times? Given the same input, the same question cannot yield “yes” on one side and “no” on the other. If we use time or memory to tell them apart, we must include it in $h$.

Conversely, if the reading sets are disjoint, ask “Can some legal path from $s$ yield this reading?” Counting the present moment as well, the first side always answers “yes” and the second always answers “no.” This proof defines the question without guaranteeing an algorithm to compute the answer.

**Try a counterexample.** A machine simply toggles between $0$ and $1$. Starting at opposite values and observing in synchrony, we always see different numbers. Yet both runs can show 0, one after zero steps and the other after one. Without a clock or extra memory, no single fixed question can permanently distinguish the two paths.

This result concerns the existence of some question that distinguishes the two sides. To preserve a question specified in advance, we must also check that its own answer stays constant on each side.

## We can even have the machine write the wrong answer at the outset

I constructed a very simple machine.

It consists of interconnected vertices. Each edge can carry only a plus or a minus sign. There are several fixed inlets and one outlet.

The machine follows just three rules.

1. Each vertex checks whether the product of all signs incident to it is positive. If the product is negative, the vertex lights up.
2. Choose any lit vertex and flip the first edge along a shortest path to the outlet.
3. Stop making corrections when all vertices satisfy the condition.

We may initialize all internal signs arbitrarily and even deliberately set the outlet to the wrong value.

Take any finite connected undirected graph without self-loops, with a single outlet vertex $D$. There may be several fixed inlets. Put $D$ in layer 1. The layer number of each other vertex is one plus its shortest distance to $D$. We measure distance out to the external endpoint of the outlet, in layer 0. Edges within a layer cannot flip. Label parallel edges separately if present.

> If we choose $D$ at this step, we can flip only the outlet edge. When $D$ is lit, we may still choose another lit vertex first.

We can now prove the following proposition.

> **For any such finite connected network with fixed inlets, whatever the initial state and whatever the legal order of corrections, the machine eventually halts and gives the same answer at the outlet.**

The proof is particularly interesting.

When every vertex satisfies the condition, multiply all the vertex equations together. Each internal edge occurs at exactly two vertices, so all internal signs cancel.

$$
(+1)^2=(-1)^2=1
$$

Only the boundary remains.

$$
\boxed{y=\prod_i a_i}
$$

Here $a_i$ are the inlet values and $y$ is the outlet value.

**Why must the machine halt?** Let $\Phi$ be the sum of the layer numbers of all lit vertices. A step can only move a light down one layer, annihilate two lights, or send one light out through the outlet. Each step decreases $\Phi$ by at least one. Every lit vertex has a path out, so the run takes at most $nH$ steps, where $n$ is the number of vertices and $H$ the highest layer number.

## Different runs, same outlet value

Start with an example we can work through by hand. Each edge carries a plus or minus sign. Both negative inlets are fixed. The internal edges and the outlet are initially positive. Each vertex multiplies its incident signs and lights up if the product is negative.

![Double circles mark lit vertices. Initially only S and R are lit.](Figures/Diamond.svg)

| Run | Edges flipped in order | Negative internal edges at termination | Outlet history |
| --- | --- | --- | --- |
| $\pi_1$ | $SR$ | $SR$ | $+$ |
| $\pi_2$ | $RD,SR,RD$ | $SR$ | $+$ |
| $\pi_3$ | $RD$, outlet, $SR$, $RD$, outlet | $SR$ | $+\to-\to+$ |
| $\pi_4$ | $SL,LD,RD$ | $SL,LD,RD$ | $+$ |

The first and fourth rows have opposite final values on every internal edge. The third row is stranger still. The outlet starts with the right answer, changes to the wrong one, and only then returns to the right answer.

**“What is the outlet value?” All four runs give the same answer. “Can internal edge $SR$ be negative?” The first row is a witness. “Must it be negative?” The fourth gives a counterexample.**

### Once the outlet vertex lights up, must we deal with it first?

Follow the second row. The first step moves the light from $R$ to $D$, so $D$ is now lit. We can still choose $S$ at the second step and move its light to $R$. The third step moves the light from $R$ to $D$. The two lights annihilate, and the outlet value never changes.

**Only when you choose the outlet vertex are you required to flip the outlet edge.**

## If we can determine the result in advance, do we still need to run the entire computation?

Consider a problem with just two variables. Can we assign truth values to $a,b$ to make the following formula true?

$$
(a\lor b)\land(\neg a\lor b)
$$

First try setting $a$ to true and $b$ to false. That fails. Can this path tell us the problem has no solution? Simply set $b$ to true and both clauses hold, whatever value we assign to $a$.

We can try every assignment in a fixed order, recording “a solution exists” as soon as one succeeds. In the end we get the unique correct answer. Even if we vary the order arbitrarily, the conclusion is the same as long as we omit no assignment.

**This already satisfies the opening equality. Yet with $n$ variables, testing every assignment individually takes $2^n$ checks.** Each clause in the example has only two literals. For general Boolean formulas, is there a uniform deterministic polynomial-time algorithm to decide satisfiability?

### Given a circuit promised to give the same answer on all inputs, one evaluation suffices

Deciding for ourselves whether it really gives the same answer on all inputs is coNP-complete.

**Proof.** Two inputs with different outputs constitute a counterexample, which we can verify with just two circuit evaluations. Thus the problem is in coNP. Now take any formula $F$, add a free switch $t$, and construct

$$
C_F(t,z)=t\land F(z).
$$

With the switch off, the output must be $0$. With it on, the output can be $1$ if and only if $F$ has a satisfying assignment. Thus $C_F$ has constant output if and only if $F$ is unsatisfiable. The result follows from the coNP-completeness of UNSAT.

> The circuit here is given explicitly, is acyclic, and has a single Boolean output. Lean checks the exhaustive search criterion and the switch equivalence. The proof above handles encoding length and complexity.

## Why is search still necessary if we know the halting time and final outlet value?

Keep the four-vertex graph. Now require that we first process the lit vertex nearest the outlet, breaking ties within a layer by a preassigned numbering. At each fork we can still choose the edge.

| Edges flipped in order | Internal edges negative at the end |
| --- | --- |
| $RD$, outlet, $SR$, $RD$, outlet | Only $SR$ |
| $RD$, outlet, $SL$, $LD$, outlet | $SL,LD,RD$ |

At step 4 the vertex can be $R$ or $L$. Choosing different edges at $S$ lights up different vertices. Both runs use the same function $v=\operatorname{pick}(s_{\text{current}})$. If we prescribe $R$ in advance as the vertex at step 4, we lose the second assignment.

Wire the same machine in five layers. Take three groups of $q$ people each. Given a list of allowed teams, each with one person from each group, can we select $q$ teams so that everyone participates exactly once?

We have encoded this three-dimensional matching problem in the internal target of the machine. If everyone belongs to some candidate team, giving priority to the nearest lit vertex makes every run take $10q$ steps and end with outlet value $+1$. Yet a terminal state meeting all the designated internal requirements is reachable if and only if the teams can be formed as required.

> We can know in advance when the entire system will halt and what the outlet will finally read. We can even prescribe which vertex to process first at each step.  
> Yet merely deciding whether certain internal outcomes can occur together can still be NP-complete.

What we prescribe is a rule that selects a lit vertex according to the current edge configuration. At a fork, we can still choose which edge the light follows next.

## Knowing the complete target can make the problem easier than knowing only part of it

Keeping the machine rules exactly the same and changing only the question can change the complexity.

| Question | Computational complexity |
|---|---|
| What is the final outlet value? | Direct computation |
| Is the product of a designated set of signs fixed? | Polynomial time |
| Is a target specifying every final edge value reachable? | Polynomial time |
| Can requirements on only some edges hold simultaneously? | NP-complete |
| Do all reachable terminal states agree on whether all designated edges are negative? | coNP-complete |

We have proved both directions of the concrete reduction from three-dimensional matching to this machine in Lean.

**Start with an example with just four choices.** Each of three groups has members numbered 0 and 1. A team takes one member from each group. Given the allowed teams below, can we pick two so that everyone plays exactly once?

$$
000\qquad 011\qquad 101\qquad 110
$$

If we pick $000$, the other team must be $111$. If we pick $011$, its partner must be $100$. Checking all four choices reveals that no two teams on the list are complementary.

With only the four combinations $000,011,101,110$ allowed, we can assign consistent values to all edges but cannot reach the required outcome. Adding $111$ gives a legal run of 16 steps.

Here each group has two members, and we may choose any lit vertex during the sixteen steps. With priority given to the nearest lit vertex, the same qualifying assignment takes twenty steps.

> The table concerns edge values at termination. The number of designated edges may grow with the input. The two-way Lean proof covers the wiring and reachability in the five-layer reduction. Complexity also requires accounting for input and certificate lengths.

## Every local outcome is possible, yet one global outcome is missing

We constructed an example in which we observe three binary symbols.

The reachable outcomes are exactly

$$
000,\ 001,\ 010,\ 011,\ 100,\ 101,\ 110
$$

The sole exception is

$$
\boxed{111}
$$

Observe any two bits and all four combinations are possible. Each bit can vary, and so can the product of any nonempty subset of the signs.

Only by imposing all three conditions together do we discover that one outcome can never be reached.

Take $n\ge2$.

We have extended the construction to any number $n$ of bits so that among all $2^n$ combinations **exactly one is missing**.

This time use two sources, four relays, and one outlet vertex $D$. Each source can choose any relay, and each relay leads only to $D$. Initially there is one light at each source. We read the edges from the first three relays to $D$, encoding positive as $0$ and negative as $1$. All variable edges start positive.

For two minus signs, send one light to each of two distinct relays among the first three. For just one, send the other light through the fourth relay. For none at all? Send both to the fourth relay. But two lights do not suffice to change the signs on all three observed edges.

In general, use $n-1$ initial lights and $n+1$ relays. Every source can reach every relay. Send one light for each bit whose sign should change, and send all remaining lights to the last, unobserved relay. Only the string with $1$ in every position is impossible.

## Quantum mechanics really does present a stranger case

Suppose we prepare three qubits in the entangled GHZ state

$$
|\Psi\rangle=
\frac{|000\rangle+|111\rangle}{\sqrt2}
$$

Three widely separated observers each measure one qubit, obtaining three signs $a,b,c$.

Each observer measures in the $X$ basis, with $(|0\rangle+|1\rangle)/\sqrt2$ and $(|0\rangle-|1\rangle)/\sqrt2$ representing plus and minus, respectively.

- Any one observer’s outcome alone is completely random.
- The joint outcomes of any two observers are still uniformly random.
- Yet the product of all three outcomes must be $+1$.

Ordinary cards can reproduce this effect. Toss two fair, independent coins and write the product of the first two numbers on a third card. These statistics alone do not reveal what is special about quantum mechanics.

Return to the entangled state above and measure $X$ at all three sites. For each sign string, the amplitude contribution from $|000\rangle$ is $1/4$ and that from $|111\rangle$ is $abc/4$.

$$
P(a,b,c)=\left|\frac{1+abc}{4}\right|^2
$$

| Product | Possible sign triples | Probability per triple |
| --- | --- | --- |
| $+1$ | $+++,\ +--,\ -+-,\ --+$ | $1/4$ |
| $-1$ | The other four | $0$ |

What most deserves our attention here is that the quantum amplitudes for the wrong outcomes can cancel exactly through interference.

I also tried a control. Replace the entangled state by an ordinary mixture, preparing 000 half the time and 111 half the time. The statistics at any one or two sites are identical. Yet the three-way product, previously always positive, is now equally likely to be positive or negative.

**Even knowing that the product must be positive leaves us ignorant of which triple of signs will occur this time.** The probability table also makes no assumption that the three answers were written down before measurement.

## With identical local readings, what experiment can reveal coherence between branches?

Introduce a square root into the measurement basis. Take $u=e^{i\theta/2}$ and label the two outcomes by $s=\pm1$.

$$
\frac{u^{-1}|0\rangle+s u|1\rangle}{\sqrt 2}
=u^{-1}\frac{|0\rangle+s e^{i\theta}|1\rangle}{\sqrt 2}.
$$

Changing branches via $u\to-u$ merely reverses the sign of the entire basis vector. The corresponding projector

$$
P_s(\theta)=\frac{I+s(\cos\theta X+\sin\theta Y)}2
$$

involves only the full angle. We can therefore eliminate this particular square-root notation entirely from the readout rule. Introducing a minus sign on only one of two coherently controlled paths would change their relative phase. That is a different physical operation.

Denote the three observers’ azimuthal angles by $\alpha,\beta,\gamma$, respectively. Let $\Theta=\alpha+\beta+\gamma$. Take the inner product of the tensor product of the three basis vectors with the GHZ state of zero relative phase. This gives

$$
\mathcal A(a,b,c)=\tfrac14(e^{i\Theta/2}+abc\,e^{-i\Theta/2})
$$

$$
P(a,b,c)=\tfrac18(1+abc\cos\Theta)
$$

Four triples give each product. Summing their probabilities and taking $q=\pm1$, we obtain

$$
\boxed{
P(abc=q)=
\frac{1+q\cos(\alpha+\beta+\gamma)}2
}
$$

This agrees with earlier [work on GHZ quantum correlations](https://arxiv.org/pdf/1102.0330#page=1).

Summing over any one observer’s sign leaves each pair of the other two signs with probability $1/4$. When the three angles sum to an integer multiple of $\pi$, the three-way product is completely determined. It is always positive for even multiples and always negative for odd ones.

## Could all the local answers have been written down in advance?

Now consider four questions. Each person receives just one input bit, with the promise that an even number of the three bits equal $1$. On receiving $0$, measure $X$ at angle $0$. On receiving $1$, measure $Y$ at angle $\pi/2$. Each person returns a sign. They cannot communicate while answering.

| Input triple | Measurements | Sum of angles | Required product |
| --- | --- | --- | --- |
| $000$ | $XXX$ | $0$ | $+1$ |
| $011$ | $XYY$ | $\pi$ | $-1$ |
| $101$ | $YXY$ | $\pi$ | $-1$ |
| $110$ | $YYX$ | $\pi$ | $-1$ |

Multiplying the three recorded outcomes solves a carry problem with perfect accuracy.

In this ideal experiment, a plus sign means that adding the three input bits produces no carry, and a minus sign means that it does. Here the three digits specify the question. In the earlier team problem, they identified the players.

Suppose each person had written down in advance how to answer on receiving $0$ and how to answer on receiving $1$. What would we get by multiplying the answers to the four questions?

Each of the six predetermined signs appears twice, so their product can only be $+1$. Yet multiplying the rightmost column gives $-1$. Every such table must therefore fail on at least one question. If the four questions are equally likely and the inputs are independent of the randomness shared in advance, even selecting a table at random beforehand gives a success probability of at most $3/4$. The three players attain this bound by always returning a minus sign.

## Two instruments report the same answer. What about the next measurement?

Prepare two identical batches of GHZ states. The two instruments display only the product of the three $X$ readings. Let us spell out what happens inside each instrument.

**A measures only the product.** It performs an ideal joint projective measurement that distinguishes only the sign of the product and preserves coherence within each outcome subspace. The original state lies entirely in the positive-product subspace. The display shows $+1$ and the quantum state remains the original $|\Psi\rangle$.

**B measures the qubits individually.** It performs an ideal projective measurement in the $X$ basis on each qubit. It computes the product, discards the individual readings, and retains the post-measurement qubits. Its display also shows $+1$. This time we are left with an equal mixture of the four $X$-basis product states with positive sign product, each of weight one quarter.

If we check only the numbers on the displays, both instruments pass every time. Now hand the qubits they have processed to a third person, who measures them individually in the $Z$ basis and checks whether all three digits agree.

Both instruments first report a positive product. After we switch measurements, one allows only $000$ and $111$, while the other gives all eight outcomes with equal probability.

![Retain the three qubits and switch to measuring $Z$. Each bar gives the probability of one three-bit string.](Figures/04-Measurements.svg)

For A, the calculation follows directly from the original expression. Each $X$-basis product state left by B gives all eight strings with equal probability in the $Z$ basis. Two qualify, so the probability is $2/8$.

**Identical measurement records can still correspond to different futures.**

> A requires a joint measurement of the three qubits. If three people read out their own results separately and later disclose only the product, they implement B.

## Must we repeat the experiment to distinguish two quantum measurements?

**The two operations give the same answer today, yet a subsequent experiment yields different statistics.** A single reading of $000$ is compatible with either instrument. Only over repeated trials does the frequency of all three bits agreeing approach $1$ and $1/4$, respectively.

If the only alternatives are these two ideal instruments and the very first reading is $001$, the probability of that result is zero for A and $1/8$ for B.

**This one trial already suffices to rule out A.**

| String observed | With A | With B | One trial tells us |
| --- | --- | --- | --- |
| 000 or 111, per string | $1/2$ each | $1/8$ each | Either is possible |
| 001, 010, 011, 100, 101, 110 | 0 each | $1/8$ each | A is ruled out |

With equal prior probabilities, guessing A when all three bits agree and B otherwise gives success probability $\tfrac12(1+\tfrac68)=\tfrac78$. This still does not guarantee correct discrimination in one trial. If we always use B and repeat the experiment independently, the probability of seeing only strings with all bits equal in $m$ consecutive trials is $4^{-m}$.

Why is this guess already optimal? For $000$ or $111$, A is four times as likely as B to produce that string. Only B can produce the remaining six strings. Assigning each reading to the instrument more likely to produce it leaves no individual contribution that can be improved.

Return to the operation $\mathfrak L$ we originally wanted to define. To describe quantum measurement, recording “which value we obtained this time” is insufficient. We must also specify the probability of each outcome and the state from which the next experiment starts after that value is obtained.

> In each trial we independently prepare the same GHZ state of zero relative phase. We compare A and B only under ideal operation. The value $7/8$ assumes equal priors, a single copy, and a final $Z$ measurement.

## Must reality select and fix a complete state at some point?

Standard unitary evolution of a closed quantum system preserves inner products. Distinct global quantum states therefore cannot all converge to the same pure state. They can nevertheless yield identical local readings.

Give $|00\rangle$ and $|01\rangle$ to two people, respectively, and allow them to read only the first qubit in the $Z$ basis. Both read $0$. Make the second qubit available as well, and the two states are still orthogonal.

A narrower and more useful restriction also holds. **In a fixed finite-dimensional space, repeatedly apply the same unitary $U$ with fixed initial state $\rho$ and fixed observable $O$. If the following sequence of expectation values actually converges as the step number increases, it is constant from the outset.**

$$
p_n=\operatorname{tr}\!\left(O U^n\rho (U^\dagger)^n\right).
$$

**Proof.** The finite-dimensional unitary group is compact, so there are increasing indices $n_j$ for which $U^{n_j}$ converges. Pass to a further subsequence so that $r_j=n_{j+1}-n_j$ tends to infinity. Then $U^{r_j}=U^{n_{j+1}}(U^{n_j})^\dagger$ tends to the identity. For any fixed $k$, we have $p_{k+r_j}\to p_k$. If the entire sequence converges to $L$, the same subsequence also converges to $L$, so $p_k=L$ for every index.

This result concerns an exact limit and a fixed unitary update. Approximate stability for most times, a finite time window, an open system, time-dependent control, or infinitely many degrees of freedom would each change the question. Actual continuous measurement may also alter the system.

Try another sense of “eventually.” Prepare the system afresh each time, perform $t$ steps, and ask just once at the end whether we hit the target. Denote the failure probability by $q_t$. If every sequence of operations drives $q_t$ to zero, must there be a step after which failure is impossible?

## We can turn a question about the infinite future into a search for finite mathematical evidence

Suppose that at each step a finite-dimensional quantum system admits a free choice among finitely many memoryless quantum operations. Once the system enters the target subspace entirely, it never leaves.

The operations form a finite nonempty set of completely positive, trace-preserving linear maps. We may specify any sequence of operations in advance. Past environments never couple to the system again. We may neither use environmental records to choose the next operation nor postselect samples on that basis. Each trial has a single measurement at the time in question.

Let $q_t$ be the probability that a measurement at step $t$ fails to yield the target outcome.

The following three statements are then equivalent.

1. For every initial state and every infinite sequence of operations fixed in advance, we have $q_t\to0$.
2. No initial state and infinite sequence of operations can keep the probability of the target outcome zero at all times.
3. There are a uniform positive integer $L$ and a constant $0\le c<1$ such that any $L$ consecutive steps guarantee

$$
\boxed{q_{t+L}\leq c\,q_t}
$$

The decision procedure has already identified an easily overlooked mode of failure. Each of two operations, repeated on its own, guarantees success within two steps. Alternating them can avoid the target forever.

Let the first operation send $a$ to $b$ and $b$ to the target $g$. Let the second reverse the roles, sending $b$ to $a$ and $a$ to $g$. Both fix $g$. Take $g,a,b$ as an orthonormal basis. Measuring in this basis and then preparing the prescribed state implements the two channels. Starting from $a$ and alternating the operations in the order given makes the system alternate between the two states $a,b$.

The theory has foundations in work on quantum Markov decision processes. See [Ying and Ying, Theorem 3.10, part 2](https://arxiv.org/pdf/1406.6146#page=7).

## Every two steps reduce the failure probability by at least half

Try another pair of operations. This time we can switch between them arbitrarily.

Consider an open quantum system with a basis of three mutually orthogonal states $g,a,b$. Choose $g$ as the target. Let $x,y$ be the respective probabilities of observing $a,b$, so the failure probability is $x+y$. At every step we may freely choose operation $A$ or $B$.

$$
A(x,y)=(y/2,x),\qquad
B(x,y)=(y/4,x+y/4).
$$

**Any two steps reduce the failure probability to at most half its previous value.** Either operation gives failure probability $x+y/2$ after one step. Substitute the result of the first step back into this expression. Starting with $A$ leaves $(x+y)/2$ after two steps. Starting with $B$ leaves $x/2+3y/8$, which is no larger. Group the $t$ steps into pairs. There are $\lfloor t/2\rfloor$ complete pairs, so

$$
\boxed{q_t\leq 2^{-\lfloor t/2\rfloor}q_0}
$$

![Starting from $a$ and always choosing $A$ halves the failure probability exactly every two steps. At step ten it is still $1/32$.](Figures/05-Decay.svg)

Starting from $a$, the failure probability after the first step is still $1$. We therefore cannot shorten the uniform contraction interval from two steps to one.

## At which step does it reach zero?

Suppose the initial failure probability is 100%.

| Steps taken | Upper bound on failure probability | Lower bound on success probability |
|---:|---:|---:|
| 0 | 100% | 0% |
| 2 | 50% | 50% |
| 10 | 3.125% | 96.875% |
| 20 | 0.09765625% | 99.90234375% |
| 40 | 0.0000954% | 99.9999046% |
| As the step count tends to infinity | 0% | 100% |

The integer recurrence in this example also yields a property that has been formally verified.

**Whenever the initial failure probability is positive, it remains positive after any finite number of steps.**

How do we prove this for arbitrary real-valued probabilities?

At every step we have $q_{t+1}=x+y/2\ge(x+y)/2$. Applying this inequality repeatedly from the initial state gives, for arbitrary real-valued probabilities,

$$
2^{-t}q_0\le q_t\le 2^{-\lfloor t/2\rfloor}q_0.
$$

Here “certainty” refers specifically to a guaranteed hit. Yet starting from $a$ we can be certain of a miss at the first step.

> An outcome can be entirely certain in the mathematical limit without being entirely certain at any finite time. When, then, does what we understand by “certainty” actually arise?

Of course, this model specifies the target subspace in advance. It has yet to explain why nature selects a particular measurement outcome.

> The bounds at step 20 are exact. At step 40 the upper bound on failure is rounded up and the lower bound on success down. The last row gives the limit. Lean checks the recurrence on nonnegative integers obtained by quadrupling the denominator at each step.

## What if all of spacetime works this way?

**What if the universe is a Turing machine that never halts, and what we mean by “an outcome has occurred” is simply that one of its answers will never change again?**

The machine itself is still running, its internal state is still changing, and there are even countless different courses of evolution.

Yet one question already has a unique answer.

An experiment leaves a number behind. The experimenter writes it on paper and sends it to a distant friend, who uses it to decide how to conduct the next experiment. Later, the original instrument is cleared.

**The instrument can return to its original condition. Has the outcome of that experiment vanished with it?**

If we read only the instrument, we can no longer find it. If we include the paper, the message received, and the later experiment, the two outcomes may still leave different traces. To say which traces can persist, for how long, and who can read them, we must specify the scope of the system, its allowed evolutions, and where messages can travel.

If two choices write $0$ and $1$ respectively on paper and the marks cannot be changed afterward, reading that one bit will always distinguish them. If the paper can be erased and the received message lost, we must reexamine which readings remain possible on each side.

The entire system keeps evolving, with a great many different internal states and paths. Yet once certain relations are established, they hold throughout every allowed subsequent evolution.

We can already study and verify this definition rigorously in finite-state models. Extending it to real quantum systems still requires addressing measurement conditions, probability, information flow, and relativistic causal structure.

Here we have expressed a “fact” as a constraint on a reading across all legal futures. This does not tell us which outcome a particular measurement will produce.

$$
\boxed{\mathfrak F_{\;?}(\mathfrak R(x))}
$$

**If several outcomes really are possible, what makes one of them occur on this occasion?**

**Appendix A · Branches and readings**

## What remains invariant when the roots of a polynomial exchange branches?

At $w=1$, temporarily label the roots of $z^n=w$ by $j=0,\ldots,n-1$, where $n>1$. Tracking the roots continuously along $w=e^{i\theta}$ gives

$$
z_j(\theta)=e^{i(\theta+2\pi j)/n},\qquad
z_j(2\pi)=z_{(j+1)\bmod n}(0).
$$

The same reasoning applies to any loop avoiding zero. Choose a continuous argument $\theta(t)$ along the entire path. Its final value differs from its initial value by $2\pi\ell$. Take the root of order $n$ of the modulus and divide the argument by $n$. If we label the branches using the same initial argument, the final label is $(j+\ell)\bmod n$.

Let $\mathfrak R$ specify the set of branches and the permutations $g$ induced by the allowed loops. If we ask only for a reading $Q$ of a single branch and require $Q(gx)=Q(x)$, the reading is constant on each orbit. If every branch is reachable from every other, only one value remains. The situation changes if we track **the relation between two branches**. For $z^n=w$, following both branches once counterclockwise adds one to each label. Their difference modulo $n$ is invariant, or equivalently, the ratio of the roots is invariant. If the two initial values may coincide, there are $n$ distinct relations. If they must differ, only $n-1$ remain.

Why avoid zero? Let $w(t)=t^2$, with $-1\le t\le1$. Both $|t|$ and $-t$ are continuous square roots starting at $+1$, yet they end at $+1$ and $-1$, respectively. Once the path passes through zero, continuity alone no longer determines which root to follow.

If there are at least two labels and the permutations can take any branch to any other, no label is fixed by all permutations. If we require only that the probabilities be invariant under these permutations, each of the $n$ branches must have probability $1/n$. This still leaves the index of an individual choice unspecified.

Let a loop $g$ update memory $m$ to $T_gm$, with readout rule $\lambda$. Require $\lambda(T_gm)=g\lambda(m)$. If a given memory remains unchanged after every loop, the label it yields must be fixed by every loop. Choosing the principal root afresh each time gives the same value at the same point, at the cost of abandoning continuous tracking around the entire loop.

> A continuous argument can be chosen piecewise along the path, adjusting adjacent pieces by integer multiples of $2\pi$. Lean checks the labels and memory once the motion is specified.

## Can two different choices leave no trace of their difference?

I also implemented two tests, one for eventual agreement and one for whether the answer can be announced after a uniform deadline. Two independent algorithms agreed on all 12,420 combinations of transition graph, initial state, and binary readout map with at most three states.

Here “agreed” means that for each question separately, both algorithms gave the same answer. **Different questions can yield different results.**

| States | Total | Uniform deadline | Eventual agreement only | No common stable value |
| --- | ---: | ---: | ---: | ---: |
| 1 | 4 | 4 | 0 | 0 |
| 2 | 128 | 104 | 0 | 24 |
| 3 | 12,288 | 6,816 | 48 | 5,424 |
| Total | 12,420 | 6,924 | 48 | 5,448 |

For $n$ labeled states there are $2^{n^2}$ transition relations, $n$ initial states, and $2^n$ binary readout maps. After enumeration, add a self-loop at each vertex with no successor. The stable value may be $0$ or $1$. In those $48$ cases, each path has its own stabilization time, yet no single deadline works for all paths.

Including four-state systems gives 4,206,724 cases in all. Of these, 1,352,140 have a uniform deadline, 18,576 have eventual agreement only, and 2,836,008 have no common stable value. When adding a self-loop to an empty row yields the same graph as one with a preexisting loop, we count the original graphs separately.

### What exactly must two different choices leave behind to remain permanently distinguishable?

We enumerated labeled transition graphs with one to three states, ternary observation maps, and ordered pairs of states. Of 124,998 comparisons, 83,232 used distinct initial states and 41,766 compared a state with itself. In 4,632 cases, the states were permanently distinguishable given the full state but ceased to be so given only the specified reading. This count did not require the two initial states to have a common predecessor.

For this last test, we used $3^n$ readout maps and $n^2$ ordered pairs per graph. We tried every yes-or-no question and compared the result with the test for intersection of the sets of readings.

## A precise mathematical link between the emergence of new facts and the impossibility of return

In [Logics of Strong Noncontingency](https://arxiv.org/abs/1505.03950), Jie Fan studies strong noncontingency in modal logic. In plain terms, whether a proposition is currently true or false, it retains its current truth value in every accessible state.

This corresponds directly to our definition of a “fact.”

Take the relation to be reachability, including zero steps. Write $N p$ for “From now on, the proposition $p$ always retains its current truth value.” If one can go from $s$ to $t$ but cannot return, choose a proposition true only at $s$ and denote it by $p$. At $s$ it is true but not fixed. At $t$ it is forever false.

Fan uses such a valuation in [Proposition 20](https://arxiv.org/pdf/1505.03950#page=9).

- The proposition in Fan’s paper concerns the symmetry of the entire relation.
- Our proposition asks whether a given state transition gives rise to a new definite fact.
- Taking the relation in that paper to be our reachability relation recovers our conclusion from a local argument in its proof.

If an instrument has at most $m$ possible readings, the set of possible readings can shrink strictly at most $m-1$ times along any history. Each strict decrease removes at least one reading, yet the current reading keeps the set nonempty. If we know only that there are $n$ reachable states, the same reasoning gives the bound $n-1$.

We are counting instants here. Many questions can become settled at the same instant. In the example of adding one to an integer, a new fact can arise at every step if we can read the integer itself.

## How input representation changes the cost of applying the same criterion

Suppose the graph is given explicitly, vertex by vertex. Add self-loops at terminal vertices before proceeding. Mark the vertices reachable from the initial vertex, then group mutually reachable vertices together. Every vertex in a group of size greater than one lies on a cycle. For a singleton, check for a self-loop.

To test eventual agreement alone, check the groups one by one to see whether a single value $y$ is read on every cycle across all groups. To test for a uniform deadline as well, start a simultaneous search from all vertices on these cycles and check every vertex reachable from them. Finding strongly connected components and performing two searches takes time linear in the number of vertices plus the number of edges.

This criterion relies on finiteness. The infinite chain $0\to1\to2\to\cdots$ has no cycles, yet the reading can alternate forever between even and odd. We cannot simply carry the finite-graph conclusion over to infinite spacetime.

### What if we are given only a circuit?

Change the representation. Encode a state in $n$ bits and specify an initial state, a deterministic successor circuit, and an output circuit. Does the reading along this trajectory eventually remain equal to $1$ forever? The problem is now PSPACE-complete.

There are at most $2^n$ states. After $2^n$ steps, inspecting $2^n$ consecutive states suffices to see the entire eventual cycle. We need store only the current state, a counter, and workspace for circuit evaluation. The space required is polynomial in the input length.

Conversely, take any deterministic polynomial-space decider that halts on every input. Encode the control state, tape, and head position in polynomially many bits. Each cell need only check whether the head is there and update according to a finite set of rules. Thus a circuit for one step can be constructed in polynomial time. Make accepting and rejecting configurations self-loops, with only accepting configurations outputting $1$. Starting from the initial state for the given input, the reading eventually remains $1$ forever exactly when the original machine accepts.

> PSPACE is the class of decision problems solvable by deterministic machines in polynomial workspace. The input includes both the circuit descriptions and the initial state.

**Appendix B · Runs and terminal states**

## If the boundary product condition holds, the interior can always be completed

First ask only whether we can assign signs so that all lights are off. We may assign every internal edge freely, setting aside the descent rule for now.

Suppose the region is connected, with $n$ vertices, $m$ internal edges, and $r\ge 1$ outlets. The only constraints are the product equations at the vertices. Once the inlets are fixed, the necessary and sufficient condition on the outlet values is

$$
\prod_{j=1}^{r} y_j=\prod_i a_i .
$$

Each admissible assignment of outlet values corresponds to exactly $2^{m-n+1}$ internal assignments.

Necessity follows exactly as in the single-outlet case. Each internal edge occurs twice among the vertex equations, so the product of all boundary signs is positive.

Why is this sufficient? Choose a spanning tree of internal edges. It has $n-1$ edges. First assign arbitrary signs to the $m-n+1$ edges outside the tree. Choose a root and work inward from the leaves. At each leaf, only the edge to its parent remains unassigned. The leaf equation determines its value uniquely. Continuing to the root leaves just one equation. Multiplying all the other equations together and applying the boundary product condition yields precisely this last equation.

**Open a second outlet.** If the inlet product is positive, both $(+,+)$ and $(-,-)$ admit completions. Either outlet can change sign while their product remains fixed.

If the graph has two components, check the boundary of each separately. A negative product on the left and a negative product on the right give a positive product overall, yet neither component admits a completion.

> Here we allow multiple outlets and consider only static assignments. The stepwise correction procedure below still uses a single outlet.

## Every legal terminal state can be obtained by superposing paths from initially lit vertices

Fix a finite, connected, undirected graph with $n$ vertices, $m$ internal edges, and no self-loops. Specify one outlet. Encode the positive and negative signs on each edge as $0,1$, respectively, so multiplication becomes XOR. A vertex is lit when the product of all signs incident to it is negative. Write $d_v=1$ in this case. Keep the inlets fixed.

Denote the outlet vertex by $D$. Put $D$ in layer 1. The layer of any other vertex is its shortest distance to $D$ plus one. Label the external endpoint as layer 0 and exclude it from the layer count. Edges within a layer cannot flip. Label parallel edges separately when present.

> At each step, choose any lit vertex. At $D$ the only option is to flip the outlet edge. At any other vertex, flip an internal edge descending one layer. Even when $D$ is lit, one may choose another lit vertex first.

Denote the layer of vertex $v$ by $h_v$. Define

$$
\Phi(s)=\sum_v h_v d_v(s).
$$

**Motion and collisions.** Moving a light to an unlit vertex or out through the outlet decreases the potential by $1$. Moving it to an already lit vertex $w$ annihilates both lights and decreases the potential by $1+2h_w$. Whenever a light is on, a legal move exists. Thus every maximal run halts. Each internal sign occurs twice in the product over all vertices, so the final outlet value must equal the product of all inlet signs.

If only the edge values at termination matter, we can compute them by superposing the paths of the individual initial lights. Conversely, any such choice of paths can be scheduled as a legal run.

**Path decomposition. For each initially lit vertex, choose a complete path descending one layer at a time and passing through the outlet. An edge changes sign if traversed an odd number of times and retains its sign otherwise. This yields exactly the reachable terminal states.**

**From an actual run to paths.** As a light moves, trace each edge it traverses. When two lights annihilate, extend both trajectories from their meeting point along the same path to the outside. Each added edge is counted twice more, leaving its final value unchanged.

**From paths to an actual run.** Each time, send out a remaining initial light closest to the outlet. Its entire descending path is clear of other lights, so it can travel all the way out. Proceed to the next light until all have left.

The first run on the four-vertex graph flipped only $SR$. Extending the paths of both lights that met at $R$ along $RD$ and out through the outlet gives exactly the third run when scheduled this way. The two runs take different numbers of steps and leave identical values on every edge.

## Satisfying the equations and actually reaching a state are distinct conditions

The three branches admit four consistent terminal states, yet only three are reachable from a single lit vertex.

Let paths from $S$ pass through one of $L,M,R$ on the way to $D$. Only $S$ has a negative inlet. All internal edges and the outlet are initially positive.

![The two edges of each branch must have the same sign at termination. The final outlet sign is negative.](Figures/Three-branches.svg)

To turn off the light at $S$, we can assign negative signs to one branch, with three choices. Making all three branches negative gives a fourth assignment. Yet the sole initial light can follow only one branch to the outlet. Each individual branch can be made negative, but all three cannot be made negative together.

We can even reduce the graph to two vertices joined by three parallel edges. The lower vertex has the outlet. Only the upper vertex has a negative inlet. All variable edges are initially positive.

Assigning negative signs to all three internal edges and the outlet makes the product positive at both vertices. The assignment is entirely consistent. Yet initially there is only one light, and it can choose only one edge to descend. **The other two edges never get a chance to flip.**

Drop only the shortest-path requirement, retaining the rule that choosing $D$ forces an outlet flip. On $A$–$B$–$D$, start with only $A$ lit. Alternately choose $A$ and $B$ to flip the same edge $AB$, returning to the initial state in two steps. With just two vertices, there is no other way to reach the non-outlet vertex. Once dark, it cannot light up again. Any remaining light can only leave through the outlet.

## Recovering a legal order from edge flip counts alone

Return to the four-vertex network. You are given a list requiring one flip of $SR$ and two of $RD$, with all other edges untouched. Without seeing the original order, can you reconstruct a legal run?

If you flip $SR$ first, the two lights annihilate immediately, making the remaining two flips of $RD$ impossible. In the order $RD,SR,RD$, by contrast, all three steps are legal and exhaust the list exactly.

Given the initial and target states, first compute only how many times each edge must flip. Leave the order undecided for now.

**Given a flip count for each edge, we can decide whether a legal ordering exists.** This test works even for a specified intermediate state with lights still on.

Let $s,t$ be the initial and desired complete edge assignments. The indicators $b_v(s),b_v(t)$ record whether vertex $v$ is lit in these two states, with $1$ for lit and $0$ for unlit. Assign each edge a nonnegative integer count $x_e$. There are two checks.

1. Edges within a layer have count zero. Each edge has odd count if its initial and final signs differ and even count if they agree. Check the outlet edge too.
2. Each vertex satisfies the balance equation below. Here $I_v$ and $O_v$ are the total arrivals and departures at the vertex on the list. Flipping the outlet at $D$ also counts as a departure.

$$
b_v(s)+I_v=b_v(t)+O_v+2c_v,\qquad c_v\in\mathbb Z_{\ge 0}
$$

**Why is this necessary?** A light can depart, remain until the end, or disappear together with another light. Each annihilation consumes exactly two lights, hence the term $2c_v$.

**Why is it sufficient?** Among vertices with departures pending, those in the highest layer have no pending arrivals. The equation forces them to be lit. Thus whenever the list is nonempty, some lit vertex has a departure pending.

Of the lit vertices with departures pending, choose one closest to the outlet and execute any listed step from it. If the next vertex is already lit, it has no departure pending. Since the present arrival is pending there, the balance surplus is a positive even number, allowing at least one annihilation. After deducting this step, the remaining list still satisfies the equations.

Repeat until the list is exhausted. The parity of each edge count guarantees that the resulting state is exactly $t$.

> Counts refer only to actual labeled internal edges and the outlet edge, directed from higher to lower layers. Before each step, check that the chosen light is still on.

## Using network flow to check a fully specified target

Assume that the initial and target states share fixed inlets and that the initial and final values of all internal edges and the outlet are given. First check, vertex by vertex, that all lights are off in the target.

For a terminal target, the path decomposition lets us treat each initial light as one unit of flow. Check that edges within a layer are required to keep their initial values, then remove them. Direct the remaining internal edges downward and connect the outlet edge to an external sink.

Let $\delta_e$ indicate whether edge $e$ must change sign, with $1$ for a change and $0$ for no change. The number $c_e$ of paths through it must have the form

$$
c_e=\delta_e+2g_e,\qquad g_e\in\mathbb Z_{\ge 0}
$$

Write $\operatorname{div}$ for outflow minus inflow at each vertex. Set the supply to $b_v=1$ at initially lit vertices and to $0$ at initially unlit ones. The external sink has supply equal to the negative of the total number of initial lights. Substitution into flow conservation gives

$$
\operatorname{div}g(v)=\frac{b_v-\operatorname{div}\delta(v)}{2}
$$

If any right-hand side is nonintegral, the target is unreachable. Otherwise we need only test ordinary integral flow feasibility. Add a supersource and a supersink and check whether a maximum flow can route the entire supply. Integral capacities guarantee an integral solution whenever a solution exists. Since the descending graph is acyclic, the integral flow $c$ decomposes into individual paths from the initial lights.

**A complete target specifies the parity for every edge.** When only some edges are specified, we must also decide whether the blanks admit a mutually consistent and actually reachable choice of parities.

Use the transformed supplies and demands $(b_v-\operatorname{div}\delta(v))/2$ in constructing the network, applying the transformation to the external sink as well. Connect the supersource to vertices of positive supply and vertices of negative supply to the supersink. Set the capacities to the respective supplies and demands. Total demand suffices as the capacity of each descending edge. With no directed cycles, a unit of flow traverses an edge at most once. The target is reachable when the maximum flow equals the total demand.

> We are comparing worst cases over entire classes of inputs. On any particular graph, relaxing a requirement of course leaves every previously feasible run feasible.

## Computing a shortest path to a complete target directly

More generally, let $s,t$ be actual edge assignments with the same fixed inlets. Write $b_v$ for the light indicator. Set $\Delta_e=s_e\oplus t_e$ and write $x_e=\Delta_e+2g_e$. First rule out any change of sign within a layer. Rearranging the balance equation gives

$$
\operatorname{out}_v g-\operatorname{in}_v g\le r_v,\qquad
r_v=\frac{b_v(s)-b_v(t)+\operatorname{in}_v\Delta-\operatorname{out}_v\Delta}{2}.
$$

Vertex parity makes the numerator even. A positive $r_v$ can supply flow, while a negative $r_v$ represents a demand that must be met. Two extra outlet flips only add steps, and removing them preserves the inequality. Give each descending internal edge unit cost per unit of flow. If all demands can be met, the minimum cost $C$ gives

$$
L_{\min}=\sum_e\Delta_e+2C.
$$

### Constructing the flow network with costs

1. For each vertex with $r_v>0$, add a zero-cost edge of capacity $r_v$ from a supersource to that vertex. From each vertex with $r_v<0$, add a zero-cost edge of capacity $-r_v$ to a supersink. The total demand is $B=\sum_v\max(0,-r_v)$.
2. Retain the orientation of each descending internal edge and give it capacity $B+1$ and unit cost $1$. Try to send the full amount $B$. Unused supply may be discarded.
3. Minimize cost among flows of value $B$. If that value cannot be attained, the target is unreachable.

Given a feasible $g$, decompose it into paths in the descending graph. Each demand vertex receives a net inflow at least equal to its demand. Keep enough paths to meet these demands and discard the excess without increasing cost. Conversely, meeting all demands leaves nonnegative integer balances $c_v$, from which an actual run can be scheduled.

> Here $\Delta_e$ includes the outlet as well. Each $g_e$ counts only the extra pairs of flips. If $B=0$, simply take $g=0$.

## Five edges change sign. Why must we take at least seven steps?

Take $P-W-S$, with paths from $S$ through $L$ or $R$ to $D$. Only $P,W$ are initially lit, and all variable edges start positive. Require $PW,SL,LD,SR,RD$ to change sign and $WS$ and the outlet to retain their signs. Start with the sequence

$$
WS,\ SL,\ LD,\ PW,\ WS,\ SR,\ RD.
$$

The two lights annihilate at $D$. To send one light down each side, $S$ must receive two from $W$. Although $WS$ ends with its original sign, it must flip twice. Thus the minimum is seven steps. The initial potential is $5+4=9$, and the only possible lengths are 7 and 9.

How can we check that some other target cannot be reached at all?

If the residual graph has no augmenting path and demand remains unmet, let $U$ consist of the original vertices unreachable from the supersource. The total flow is less than $B$, so no distance-decreasing internal edge of capacity $B+1$ can be saturated. Hence no such edge enters $U$ from outside. A cut capacity below $B$ implies $\sum_{v\in U}r_v<0$. The number of initial lights in this set is less than the number of final lights there plus the number of edges leaving the set that must flip an odd number of times. The list of vertices itself certifies impossibility.

The cut capacity is exactly $B+\sum_{v\in U} r_v$. Summing the inequalities over $U$ leaves only nonnegative outgoing flow on the left, while the right-hand side is negative.

The input explicitly lists the graph and individual edges. Total demand is $B=O(n+m)$. Starting from zero flow, repeatedly find an augmenting path of minimum total cost in the residual graph and send one unit along it. Reverse edges carry the opposite cost. Why does each step preserve optimality? The zero flow is optimal initially. If the current flow is cheapest for its value, the residual graph contains no negative-cost cycle. Take any integral flow whose value exceeds the current flow value by one. Its difference from the current flow decomposes in the residual graph into an augmenting path and some cycles. The additional cost is therefore at least the cost of the cheapest such path.

Each step takes only polynomial time. This gives a polynomial-time algorithm for the minimum number of steps to a complete target.

> The shortest-path algorithm agreed with step-by-step search on 80,868 initial-state and target combinations. For 582 reachable targets, even a shortest run had to flip some edge at least twice. We used labeled connected simple graphs on one to four vertices, enumerating outlets, initially lit sets, and complete masks of sign changes.

## The exact structure of the possible run lengths for a given terminal state

> If we prescribe the running time of the entire process and even which vertex to process first at each step, how many of the originally reachable outcomes remain?

First fix the final value of every edge. Assume the target is indeed reachable.

Let the complete initial state be $s$, the complete target $t$, and the shortest run length $L$. Then the possible run lengths are exactly

$$
\boxed{L,\ L+2,\ L+4,\ \ldots,\ \Phi(s)-\Phi(t)}
$$

No admissible intermediate length is missing.

Here $L$ is the minimum number of steps and $\Phi$ is the sum of the layer numbers of the lit vertices. We allow checks midway through a run, so $t$ may still have lights on.

Return to the four-vertex graph. Vertex $S$ is in layer 3 and $R$ in layer 2. Initially $\Phi(s)=5$. At termination $\Phi(t)=0$.

| Complete terminal state | All possible step counts |
| --- | --- |
| First internal state, only $SR$ negative, outlet $+1$ | 1, 3, 5 |
| Second internal state, $SL,LD,RD$ negative, outlet $+1$ | 3, 5 |

A single flip of $SR$ reaches the first state. The second requires at least three distinct internal edges to change sign, ruling out a one-step run. Flipping $SL,LD,RD$ in that order takes exactly the three steps needed.

At termination, $S$ has a negative inlet, so exactly one of $SL,SR$ is negative. Once we choose which one, the conditions at $L,R$ determine the other two edges.

## Why are there no gaps?

Consider the first internal state. Flip $SR$ in one step and the two lights annihilate at $R$. Suppose instead we first flip $RD$ to move the light at $R$ to $D$, then flip $SR$ to send the light at $S$ to $R$, and finally flip $RD$ again. The lights now annihilate at $D$.

The two flips of $RD$ cancel. The outlet stays positive throughout, and we still obtain the first sign assignment. This is how one step becomes three.

**Why add exactly two steps at a time?** When a light moves closer to the outlet or leaves through it, the potential decreases by $1$. If two lights annihilate in layer $h$, they were previously in layers $h+1$ and $h$, so the potential decreases by $1+2h$. This excludes every step count of the opposite parity.

Any run shorter than the upper bound contains an annihilation. Suppose the original step moved a light from $v$ to an already lit vertex $w$. Choose any descending edge from $w$ and call its other endpoint $u$. Replace the original step with three steps.

$$
w\to u,\qquad v\to w,\qquad w\to u
$$

The first step turns off the light at $w$, the second turns it on, and the third turns it off again. The extra edge flips twice, restoring every sign to its value after the original step. If $w$ is the outlet vertex, simply use the outlet edge.

Keep adding two steps at a time until the length equals the potential difference. **Every admissible length is attainable, and the interval may consist of a single number.**

### What if we prescribe the final signs of only some edges?

**If success depends only on the terminal state and at least one run succeeds, success is possible at every other length from the shortest successful run up to the initial potential, inclusive.**

The reason is simple. Every acceptable complete terminal state $t$ satisfies $\Phi(t)=0$. The corresponding intervals of step counts all have the same right endpoint $\Phi(s)$. Choose a shortest successful run. Its terminal state alone already realizes the entire interval.

## Fixing the running time while preserving every reachable terminal state

We impose the following additional rules.

- Always give priority to a lit vertex closest to the outlet.
- Break ties according to a predetermined numbering.
- Retain the freedom to choose a legal descending edge.

The result is

$$
\boxed{
\mathcal T_{\mathrm{nearest}}(s)
=
\mathcal T_{\mathrm{all}}(s)
}
$$

Here $\mathcal T$ denotes the set of all reachable complete terminal states.

In other words, **every terminal state that was reachable before is still reachable.**

Moreover, all runs to termination have exactly the same length.

$$
\boxed{T=\Phi(s)}
$$

Take any previously reachable terminal sign assignment. For each annihilating pair, extend both paths along the same route to the outside. Each initial light now has a complete route of its own. All extra flips come in pairs, preserving the final sign assignment exactly.

Now apply the new rule to these routes. The first light it selects is already among those closest to the outlet. Every vertex closer to the outlet is dark, so the light can advance one step without colliding. If still inside the graph, it is immediately closer to the outlet than any other light.

Until it leaves through the outlet, the next step must select it again. Following its assigned route takes it all the way out. All other lights remain at their starting vertices. Repeat the procedure when the next light is selected.

**Every route can be completed under the new rule.** Each edge retains the original parity of its flip count, giving exactly the assignment we started with. Conversely, every step under the new rule is legal under the original rule, so no new terminal state can arise.

No annihilations occur, and each step decreases $\Phi$ by exactly $1$. The initial potential gives the number of steps to termination. This is the specific length we can prescribe. We cannot arbitrarily replace it with a smaller one.

## Exact worst-case step counts

More intriguingly, for the same initial state, correcting the error closest to the outlet first takes the longest, while correcting the farthest error first takes at most $n$ steps.

- **Always choose a nearest lit vertex.** Downstream vertices must be dark, so the potential drops by exactly $1$ per step. The longest run from a given initial state therefore has length $\Phi(s)$. Sort the distances in nondecreasing order. The distance in position $j$ is at most $j$. An entirely lit chain with an outlet at one end attains equality, giving the exact global worst case $n(n+1)/2$.
- **Always choose a farthest lit vertex.** Once corrected, it cannot be relit by a light higher up, and lights cannot pass between vertices in the same layer. Thus each vertex is processed at most once, giving at most $n$ steps. This policy can still miss a shortest run.
- **Every lit vertex takes one step per round.** Select moves according to the lights on at the start of the round, one edge per light, and combine all flips by XOR. Execute the same moves sequentially from nearest to farthest. No initially lit vertex changes before its turn, giving a legal serial order. The highest lit layer drops by at least one per round, so at most $\max_v h_v$ rounds suffice. We count rounds here. Several simultaneous flips still require separate units of work.

Farthest first does not guarantee a shortest run. On the four-vertex graph, first choose $S$ and flip $SL$. This light is indeed farthest. But $S$ will never light up again, and $SL$ cannot flip back. The chance to halt in a single step by flipping only $SR$ is gone.

Consider also a seven-vertex graph with internal edges $65,53,54,31,42,10,20$, outlet vertex $0$, and initially lit vertices $3,4,5,6$. Farthest first forces $6\to5$ as the first move, annihilating two lights. One way to break ties within layers gives $3\to1$, $4\to2$, $1\to0$, $2\to0$. The two remaining lights annihilate at the outlet vertex, for five steps in all. Taking $5\to3$ first, then $6\to5$, and finally $5\to4$ halts in just three steps. This order yields a different assignment. Nearest first reaches both assignments, always in fifteen steps.

> Parallel updates schedule moves synchronously. When several edges flip simultaneously, each flip still counts separately toward the work done.

**Appendix C · Three-dimensional matching and step counts**

## Why did we use exactly five layers in the first place?

We now fix the rules and change only the question. Given a network, initial values, and target signs for some edges, is there a legal run satisfying all these requirements simultaneously at termination? The number of designated edges may grow with the input.

**Can we still encode a computational problem just as hard with only four layers?**

| Network | Polynomial-time solution | NP-completeness established at |
|---|---:|---:|
| No parallel edges | At most four layers | Five layers |
| Parallel edges allowed | At most three layers | Four layers |

The outlet vertex is in layer 1. The external endpoint does not count as a layer.

The key to solving the problem on four-layer simple graphs is that each vertex in layer 2 has just one descending edge to the outlet vertex. Using the path decomposition already proved, we can reduce the problem to perfect matching in a general graph.

With five layers we can already construct a reduction from three-dimensional matching.

Allowing parallel edges lets us replace paths through two distinct relay vertices by two parallel edges, reducing the number of layers needed for this change in complexity.

Why NP-complete? A run takes at most $nH$ steps, so we can verify a yes answer step by step. Hardness follows from the three-dimensional matching construction below. Both columns of the table can hold simultaneously. We need not assume $\mathrm P\ne\mathrm{NP}$.

Let us first draw the five-layer network.

Let $X,Y,Z$ be pairwise disjoint sets of $q\ge 1$ elements each, with allowable teams listed in $T\subseteq X\times Y\times Z$. Each $x$ and each $y$ has one negative inlet. No other vertex has an inlet, and all variable edges are initially positive. If some $x$ or $y$ never appears, replace the instance outright with the unsolvable four-team instance $000,011,101,110$.

![Part of the five-layer network. Each person may belong to several candidate teams. Each team vertex connects downward only to its own z.](Figures/Five-layers.svg)

Designate only two kinds of edges. The edge from each team vertex to its $z$ must end positive. Both edges from each $z$ to its two dedicated relay vertices must end negative. Leave the remaining edges unspecified.

> The input explicitly encodes a finite graph. Layer numbers are shortest distances to the external endpoint. The classification in the table is proved on paper. The size of the five-layer graph and the matching equivalence also have Lean proofs.

## How can a pair of lights represent a team?

| Distance to the outside | Vertices and downward connections | Final requirement |
| --- | --- | --- |
| 5 | Each $x,y$ connects to every triple containing it | Any |
| 4 | Each triple vertex connects only to its own $z$ | Edge positive |
| 3 | Each $z$ connects to two private relays | Both edges negative |
| 2 | Each relay connects to the common outlet vertex $D$ | Any |
| 1 | $D$ connects to the external endpoint | Any |

**Inferring teams from the terminal state.** A team vertex receives at most two paths, from its own $x$ and $y$. The edge to $z$ must be positive at termination, so either zero or two paths can pass through it. Both branches from each $z$ must change sign, so each such vertex must receive at least two paths.

The graph has only $2q$ initial lights, just enough for two paths per $z$. Both must come from the same team. Each $x$ and $y$ is used exactly once, so the selected teams form a perfect three-dimensional matching.

**Constructing a run from the teams.** First send the light at $x$ through the team vertex and $z$ to $D$, leaving the outlet unflipped for now. Then send the light at $y$ through the same team vertex, the same $z$, and the other relay to $D$, where the two lights annihilate. This takes eight steps per pair and $8q$ steps in all.

If parallel edges are allowed, replace the two relays by two separately labeled edges directly from $z$ to $D$. The same counting argument holds, and each pair needs only six steps. This reduces five layers to four. Both networks grow linearly in the size of the team list and the number of people.

The five-layer graph has $5q+|T|+1$ vertices and $4q+3|T|$ internal edges. Even if we ask only whether the specified signs can appear simultaneously at some instant, without waiting for termination, the answer is the same.

## Four three-bit strings distinguish static solutions from reachable states

Give each of the three groups two elements labeled $0,1$. The allowed triples are

$$
000,\qquad011,\qquad101,\qquad110.
$$

For two triples to cover all elements, the second must be the bitwise complement of the first. No such pair appears here. Hence the five-layer network admits no legal run satisfying the requirements.

**Yet the equations have a solution.** Set both source edges into $000$ and both into $110$ negative, and all other source edges positive. Set all edges descending from triples positive, all edges on either side of the relays negative, and the outlet positive. Every vertex passes the check. The problem is that both selected triples lead to $z=0$. The other $z$ never actually receives its pair of inputs. The static equations see only parity and miss this deficit.

Replace $110$ by $111$, or keep the original four triples and add $111$. Both lists now allow us to select $000$ and $111$. Eight steps per team give sixteen steps to termination.

Why is the answer unchanged if the specified signs need only occur together at some point in a run?

**A qualifying terminal state implies a matching.** Each of the vertices $x,y$ can send out a light at most once. Each triple receives at most two lights and must send an even number downward, hence either zero or two. Each $z$ needs an odd number of flips on each of its two edges, requiring at least two arrivals. The total supply of only $2q$ forces each $z$ to receive exactly one complete pair. A triple that sends two lights must use both of its source vertices $x,y$. These triples give precisely the required matching. Necessity still holds if we require the specified signs only at some instant.

This reverse argument counts only lights actually sent. It never assumes that all lights are off. Conversely, given a matching, the eight-step procedure for each pair reaches termination, so there is certainly an instant when the specified signs can be read.

## Even with a fully determined running time, the internal state can still encode an NP-complete problem

Suppose each of the three groups has $q$ elements. First consider the case where a perfect matching exists. Choose one such matching and fix the corresponding complete terminal state as well.

| Mode of operation | Successful run lengths |
|---|---:|
| Annihilation at $D$ | $8q$ |
| Extension allowed pair by pair | $8q,8q+2,\ldots,10q$ |
| Nearest light first, enforced | $10q$ |

Each $x$ and each $y$ contributes one initial light, giving $2q$ lights, all in layer 5. Thus $\Phi(s)=5\times 2q=10q$. The fixed inlets carry exactly $2q$ negative signs, so the outlet must read $+1$ at termination.

Even if every run must take exactly $10q$ steps, the existence of a terminal state meeting the specified target remains equivalent to the given three-dimensional matching problem.

**Lean has also verified both directions of this equivalence for the fixed-length version.**

Given a perfect matching and free choice of lights, **we can first fix one complete qualifying terminal state and then reach it in any of the following numbers of steps.**

$$
\boxed{8q+2j,\qquad j=0,1,\ldots,q}
$$

With nearest lights given priority and the order within each layer fixed, the only freedom left is the choice of descending edge. When it is the turn of an $x$, to which team should it hand its light? This choice must be compatible with everyone else’s choices simultaneously.

> Here $q$ is the group size in the network actually constructed. If a person has no candidate team and we substitute the fixed unsolvable instance, $q$ refers to the group size after substitution. A length counts as successful if some qualifying terminal state is reachable in that many steps.

## How can we reach the same assignment in sixteen, eighteen, or twenty steps?

The earlier list with the extra $111$ already admits a successful 16-step run. Now change the requirement so that the answer must be submitted after exactly 20 steps. Does the instance become unsolvable?

No. On this graph, 16, 18, and 20 steps all work. For each team, instead of letting the two lights annihilate at $D$, we can let each flip the outlet once. This adds two steps, and the two flips restore the original outlet value. We can make this change once for each of the two teams.

| Team $000$ | Team $111$ | Total steps | Outlet flips |
| --- | --- | --- | --- |
| Annihilate at $D$ | Annihilate at $D$ | $8+8=16$ | 0 |
| Leave separately | Annihilate at $D$ | $10+8=18$ | 2 |
| Leave separately | Leave separately | $10+10=20$ | 4 |

Across the three rows each internal edge is traversed the same number of times. Only the outlet flip count changes. All three rows yield the same complete sign assignment.

In general, among $q$ pairs, choose any $j$ to leave separately. Each such change adds two steps. Thus for the same terminal state, as $j$ ranges from $0$ to $q$, every length $8q+2j$ is attainable.

### What if the list does not include $111$?

Restore the list $000,011,101,110$. With nearest lights first, every run still takes 20 steps, and the outlet still ends positive. Yet if all designated edges met their requirements, the argument recovering teams from a terminal state would yield two complementary teams. The list contains no such pair, so this time we cannot produce even one qualifying terminal assignment.

With four teams there are 60 terminal assignments, none qualifying. Adding $111$ gives 134 assignments, exactly one of which qualifies.

## Can we do it in fewer steps?

Award 1 point per lit team vertex, 2 per lit $z$, 3 per negative edge from a $z$ to a relay, and 1 per negative edge from a relay to $D$. The initial score is 0. Each step adds at most 1 point. For example, leaving a $z$ necessarily turns off its light, losing 2 points, while an edge turning negative adds at most 3.

The outlet in layer 1 scores nothing. Leaving an $x$ or a $y$ can light at most one team vertex, gaining one point. Leaving a team vertex first costs one point, and lighting a $z$ adds at most two. Leaving a relay can gain only one point on its edge to $D$. Flipping the outlet leaves the score unchanged.

Once the requirements hold, $2q$ branch edges are negative, contributing $6q$ points by themselves. At termination the edges on either side of each relay must agree, adding $2q$ points. A qualifying halt therefore requires at least $8q$ steps. Combining the potential bound and parity, a qualifying halt in exactly $k$ steps with free choice of lights is possible **if and only if a perfect matching exists, $8q\le k\le10q$, and $k$ is even**.

Why can every one of these lengths yield the same assignment? Given a matching, first let each pair of lights annihilate at $D$. Then change one pair at a time to separate departures. Each change adds only two outlet flips.

Given a perfect matching, if we allow a check midway through a run, just $6q$ steps suffice to satisfy all designated edges. Send the lights in each pair to the two separate relays and wait before moving either toward $D$. Once all teams have done this, the designated conditions hold, yet lights remain on at the relays.

### What if we always choose a farthest light first?

Always choosing a farthest light processes each team vertex at most once. To keep its outgoing edge positive, we must never traverse it, so $z$ cannot receive any light. Thus for $q\ge1$ the requirements cannot be met even midway through a run.

> Assume $q\ge1$ and a candidate team for every $x,y$. The lower bound of $6q$ for an intermediate check and the exact range at termination have formal proofs. The run described above, waiting at the relays, attains the intermediate bound.

**Appendix D · Designated edges and counting**

## Why does checking agreement on “Are all designated edges negative?” add a “co”?

Ask whether all reachable terminal states give the same answer to “Are all designated edges negative?” The number of designated edges may grow with the input. If two complete halting runs give opposite answers, checking them step by step refutes agreement. Both runs obey the triangular step bound, so the counterexample certificate has polynomial length.

In the five-layer graph, attach to each team vertex an initially lit private leaf leading only to that team. If an element $z$ belongs to $r_z$ teams, give $z$ a total of $r_z+2$ private relays. Require every edge from a team to its $z$ and every edge from a $z$ to a relay to end negative.

After extending annihilating paths to the outside, each team vertex must send out an odd number of paths. It receives one from its leaf and may receive one each from its $x$ and $y$, so it sends either one or three. There are exactly $|T|+2q$ relays, each requiring at least one path. There are also exactly $|T|+2q$ paths. Thus each relay receives exactly one. For each $z$, its $r_z$ teams together send $r_z+2$ paths, so exactly one team uses both $x,y$. This yields a perfect matching. Conversely, given a matching, let each selected team send three paths and each other team one, then distribute the paths at each $z$ one per relay.

Even with a perfect matching, we can deliberately send all paths at each $z$ to its first relay, leaving at least one edge positive and obtaining a “no.” Thus both answers occur when a matching exists, and all answers are “no” otherwise. By the NP-completeness of three-dimensional matching and the counterexample certificate above, agreement is coNP-complete. Here $q$ must be at least one. First map inputs missing an $x$ or a $y$ from the team list to the fixed unsolvable instance.

The same construction answers another question. If we ask only whether some reachable terminal state makes all these edges negative, this existence problem is NP-complete.

## Is the problem still hard if every target sign is positive?

Return to the five-layer graph with just two relays per $z$ and no private leaves. All variable edges start positive, and each element of $X,Y$ still contributes one initial light. Now also give each relay a negative inlet to light it up. Require all edges from teams to their $z$ and from relays to $D$ to be positive at termination. Each relay starts with one light, and its outgoing edge must be traversed an even number of times. Hence an odd number of paths must arrive from $z$. Only $2q$ paths arrive from outside the relays, and there are exactly $2q$ relays, so each receives exactly one. Thus each $z$ receives exactly two paths. The positive signs on the teams’ outgoing edges force both paths to come from the same team. Working backward gives a perfect matching. Conversely, given a matching, simply route each pair to the two relays accordingly.

If we ask only whether the requirements hold at some instant, all signs in question are already positive initially. “At termination” is indispensable here.

### Two further directions worth pursuing

First, how many designated edges must a light encounter on its way to the outlet for the choice to become this hard?

Second, if we can quickly decide whether a solution exists, can we also count all solutions?

| Question | Result |
|---|---|
| At most one designated internal edge per descending path | Polynomial-time algorithm for any number of layers |
| At most two designated internal edges per descending path | Already admits an NP-complete problem |
| Three-layer simple graph, existence of a qualifying terminal state | Solvable in polynomial time |
| Three-layer simple graph, number of distinct qualifying terminal states | #P-complete under standard polynomial-time Turing reductions |

Thus even on the same machine, **deciding whether an outcome is possible and determining exactly how many distinct outcomes are possible can have very different computational complexities.**

## A complexity boundary between one and two designated internal edges per descending path

We retain the single-outlet sign network. At each step a light moves one layer closer to the outlet along a descending edge. Two lights disappear on meeting, and a light at the outlet vertex can leave by flipping the outlet edge. At termination, the designated edges must simultaneously have the prescribed signs. Paths may share edges without additional capacity constraints.

Edges within a layer cannot change sign, and the number of initial lights determines the parity of outlet flips. Reject immediately if any specified value conflicts with either condition. In what follows, assign labels only to designated descending internal edges. Give each flippable internal edge weight $1$ if designated and $0$ if left unspecified. Among all complete descending paths starting at any initially lit vertex, let $K$ be the maximum path weight. With no initial lights, set $K=0$.

| Allowed inputs | Satisfying partial edge specifications at termination |
| --- | --- |
| At most one designated internal edge per path | Polynomial time, any number of layers |
| At most two designated internal edges per path | NP-complete even on five-layer simple graphs |

There is no need to enumerate all paths. Assign zero to the outlet vertex $D$ and compute the following for the other vertices in order from lower layers to higher ones.

$$
H(v)=\max_{e=(v,w)}\bigl(\omega(e)+H(w)\bigr)
$$

Here $\omega(e)$ indicates whether the edge is designated, and the maximum ranges only over descending edges. Maximizing $H(v)$ over the initially lit vertices gives $K$. Process parallel edges individually.

**Why is one edge simple enough?** By path decomposition, each initial light may choose a complete path independently. We then combine traversal counts modulo two. If $K\le 1$, we need record only the single designated edge each path traverses, or the empty label if it traverses none.

A layer-by-layer recurrence lists all available labels for each light. The outlet vertex allows only the empty label. Along an undesignated edge, inherit the labels of the next vertex. Along a designated edge, record the edge itself. Only vertices reachable from initial lights need processing.

Each edge required to change sign must be chosen an odd number of times, and each required to retain its sign an even number. The empty label is unrestricted. The decision problem thus reduces to a single perfect matching problem on a general graph.

## What changes between one edge and two?

Suppose there are $m$ initial lights and $a$ internal edges required to change sign. If $a>m$, no solution is possible under $K\le 1$. Otherwise construct an undirected graph.

1. Create one vertex per initial light and one per internal edge required to change sign. If $m-a$ is odd, add a vertex for the empty label.
2. Connect each label vertex to every light allowed to choose it. Connect two lights whenever they share an available label. Never connect two label vertices.

Given a legal assignment, first reserve one light for each edge requiring odd parity. Pair the remaining lights of each label. If an odd number of lights carry the empty label, pair the extra one with the empty-label vertex. Conversely, in a perfect matching, a light either takes the corresponding label or shares a common label with its partner. All parity requirements hold. With no initial lights, the empty matching on the empty graph also counts as perfect.

### When two edges are allowed, five layers suffice

Reuse the five-layer construction for three-dimensional matching. Every path from an $x$ or a $y$ passes through a team vertex, the team’s $z$, a relay, and the outlet vertex. It encounters exactly two designated internal edges.

- The edge from the team vertex to $z$ must end positive, forcing the team either to be unused or to receive paths from both its $x$ and its $y$.
- The edge from $z$ to the chosen relay must turn negative. Each $z$ has two such branches, forcing it to receive at least one pair.

There are only $2q$ initial lights, so each $z$ receives exactly one pair. Conversely, a perfect matching yields the corresponding paths. The construction has polynomial size, and each run takes only polynomially many steps, establishing NP-completeness.

**The boundary concerns how many designated edges a single path encounters.** The graph as a whole may contain many. The argument allows multiple paths to share an edge and does not apply directly to network flows with general capacity bounds.

## How many distinct assignments can two lights leave behind?

First apply the label matching graph to an example with just two lights. The top-layer vertices $x_0,x_1$ are lit. The middle layer contains $y_0,y_1$. Each $x$ has one negative inlet and can reach either of the two $y$ vertices. The two descending edges $y_0D,y_1D$ both lead to the outlet vertex $D$.

All variable edges start positive. Now require only that $y_0D$ and $y_1D$ both end negative. **Can we do it?**

Yes. Route the first light through $y_0$ on the left and the second through $y_1$ on the right. Each designated edge flips once. In the label matching graph, each light is matched to one label requiring a sign change.

**How many distinct qualifying terminal assignments are there in all?**

| First light via | Second light via | Result of the two paths |
| --- | --- | --- |
| $y_0$ | $y_0$ | Fails, both designated edges end positive |
| $y_0$ | $y_1$ | $x_0y_0$ and $x_1y_1$ |
| $y_1$ | $y_0$ | $x_0y_1$ and $x_1y_0$ |
| $y_1$ | $y_1$ | Fails, both designated edges end positive |

The answer is two. In both, the two designated edges are negative and the outlet is positive. Those three readings alone cannot distinguish the assignments. Listing the four upper internal edges as well reveals that one assignment connects straight across and the other crosses over.

Take the straight assignment. Sending out the light at $x_0$ and then the one at $x_1$ takes six steps. Letting the two lights annihilate at $D$ takes only four. Whatever the order of moves, this assignment is counted just once.

The two qualifying rows list the upper edges that turn negative. Set both $yD$ edges negative as well and the outlet positive to complete the terminal assignment.

## The complexity of deciding existence versus counting distinct terminal states

Consider a three-layer simple graph. The top layer is $X$ and the middle layer $Y$, with $q$ vertices each. The bottom layer contains only the outlet vertex $D$. Each $x$ has a negative inlet. All other vertices start dark, and all variable edges start positive.

Given a bipartite graph, wire $X$ to $Y$ according to its edges. Connect each $y$ by one edge to $D$. The only target requirement is that all $yD$ edges end negative.

**Each complete path traverses only one designated edge. Thus deciding whether a solution exists takes only polynomial time.**

Now ask a different question. Recording all internal edge signs and the outlet sign for each qualifying terminal state, how many distinct assignments can we obtain? If two runs leave the same assignment, count it once.

Each $x$ chooses exactly one path. Each $yD$ must be traversed at least once. With only $q$ paths in all, each $y$ receives exactly one. The chosen $xy$ edges form a perfect matching of the bipartite graph.

Conversely, every perfect matching gives a terminal state. The matched $xy$ edges are negative, the remaining $xy$ edges positive, all $yD$ edges negative, and the outlet sign is $(-1)^q$. Thus a complete qualifying terminal state uniquely determines the perfect matching, and a perfect matching uniquely determines the terminal state. Denote the sets of perfect matchings and qualifying terminal states by $\mathcal M$ and $\mathcal T$, respectively. Then

$$
\#\mathcal M=\#\mathcal T
$$

If any $x$ has no neighbor, the original count is zero, so return zero directly. If a connected unsolvable graph is required, connect two $x$ vertices only to the first $y$, keeping both $y$ vertices connected to $D$.

To compute the permanent of the binary biadjacency matrix, multiply the entries for each pairing and sum over all permutations. Each perfect matching contributes exactly $1$. [Valiant’s original proof](https://www.math.cmu.edu/users/af1p/Teaching/MCC17/Papers/permanent.pdf#page=1) establishes counting hardness. In the other direction, guess a complete sign assignment bit by bit in a fixed order and check the designated edges and reachability of the complete terminal state. Each feasible assignment has exactly one accepting branch. Thus, under polynomial-time Turing reductions, **counting distinct qualifying terminal states is #P-complete.**

> Require $q\ge1$. Handle the unsolvable case of an isolated $x$ first. The sum of products for the binary biadjacency matrix is also called the permanent. Count each distinct terminal state once.

## Why does matching work with at most four layers?

Begin with two checks. Edges within a layer never flip, and the outlet flip count has the same parity as the initial number of lit vertices. Reject immediately if any specification conflicts with either condition. Treat each complete path from an initial light as one unit to allocate.

Label the layers of a four-layer simple graph from highest to lowest by $A,B,C,\{D\}$, treating missing upper layers as empty. The key is that **each $c\in C$ has exactly one edge to $D$.**

Layer 4 has no incoming paths from above. In that layer, each initially lit vertex chooses exactly one descending edge, and each dark vertex chooses none. At each vertex, discard choices violating its local specifications. Reject if any such vertex has no legal choice left.

We must next allocate units starting in $A$ and $B$. A unit of the former kind can enter any allowed $b\in B$, while one of the latter starts at its own $b$. Each then chooses an edge $e=(b,c)$ and must follow $cD$ thereafter.

**At first sight, one path may have to satisfy two edge requirements simultaneously.** But if $e$ is designated, we already know its parity contribution to $cD$ and can subtract it in advance.

Let $S_c$ be the set of designated edges entering $c$, and let $b_c$ indicate whether that vertex is initially lit. When $cD$ is designated, the remaining parity requirement on undesignated incoming edges is

$$
r_c=\left(\delta_{cD}-b_c-\sum_{e\in S_c}\delta_e\right)\bmod 2
$$

Thus we need to record only one label per route. In the table below, the count is the total number of units choosing the same label.

| Edges on the path | Label | Required count |
| --- | --- | --- |
| $e$ designated | $e$ | Same parity as $\delta_e$ |
| $e$ unspecified, $cD$ designated | $c$ | Same parity as $r_c$ |
| Both edges unspecified | $\ast$ | Unrestricted |

Retain all available labels for each unit. Conversely, once a label is chosen, we can take an actual path yielding that label. Different paths may share edges. Only one question remains. How can all units make their choices simultaneously?

> Here $\delta_e$ still indicates whether the initial sign must change. Edges required to retain their signs are checked as well. Initial lights in layer 2 are already included in $b_c$. An initial light at the outlet vertex affects only the outlet.

## A single undirected graph suffices for the allocation

Create a label for every designated $e=(b,c)$. Whenever $cD$ is designated, create a label for $c$ as well. Even if no path can choose a label, the resulting count of zero must satisfy its requirement.

Each unit must choose one allowed label. An ordinary label $a$ requires a count of the form $r_a+2j$, where $j$ is a nonnegative integer. There is also an empty label $\ast$ with unrestricted count, available only to units that allow it.

Let $m$ be the total number of units. If the minimum counts for the ordinary labels sum to more than $m$, there is no solution. Otherwise, the parity of the final count for the empty label is already determined.

$$
r_\ast=\left(m-\sum_{a\ne\ast}r_a\right)\bmod 2
$$

**Construct a graph.** Create one vertex per unit and $r_a$ vertices per label, treating the empty label in the same way. Connect each label vertex to all units that may choose it. Connect any two units sharing an available label. Do not connect label vertices to one another.

**Why is this equivalent?** Given a legal allocation, first set aside $r_a$ units of each label to match its label vertices. Pair the remaining units of each label. Conversely, given a perfect matching, a unit matched to a label vertex takes that label, and two units matched together choose any common label. All count requirements hold.

The graph has at most $2m$ vertices. A perfect matching algorithm for general graphs therefore decides feasibility in polynomial time.

### What if there are at most three layers and parallel edges?

Begin with the same check of the first edge in layer 3. A unit in layer 3 chooses an allowed layer-2 vertex $c$, while a unit in layer 2 stays at its own $c$. Let $r_c$ count the parallel edges from $c$ to $D$ required to change sign.

- If all these edges are designated, assign one unit to each edge required to change sign. The remaining units can travel in pairs along the same edge. The total count must have the form $r_c+2j$.
- If any edge is unspecified, all excess units may use that edge once the minimum counts are met. Units that can reach such a $c$ may also choose the empty label.

This brings us back to the same matching graph. In fact, the four-layer simple-graph proof also permits parallel edges in the upper layers, provided each layer-2 vertex still has exactly one edge to $D$.

**Appendix E · Unspecified edges, products, and cycles**

## Must the problem get harder as more edge values are left unspecified?

The derivation reveals two ways to solve it, approaching the problem from opposite directions.

- If the unspecified edges form no cycles, we can fill in their values one by one, starting at the leaves, however many values are missing.
- If very few edges require independent checks, we can track just those edges and ignore the details of what happens on the others.

Suppose only one internal edge remains unspecified. Look at either endpoint. At termination, the product of all signs incident to this vertex must equal $+1$. Since we know all the other signs, this determines the remaining sign. If the other endpoint requires a different sign, we can immediately conclude that there is no solution.

Let us take this idea further. First check the edges within each layer and the outlet, and treat their values as known. **As long as the unspecified internal edges form no cycles, we can determine their values one by one, starting at the leaves. If the vertex constraints conflict, no completion exists.** Finally, we must still apply the algorithm for a complete target to check reachability.

### What if the unspecified edges contain cycles?

Retain all internal edges joining consecutive layers, whether or not any initial light can reach them. Call this graph $G=(V,E)$. It is still connected, since every vertex has a shortest path to the outlet. Let $U$ denote the set of unspecified edges in this graph. The subgraph on these edges has $c$ connected components, counting isolated vertices. Write

$$
d=|E|-|V|+1,\qquad r=|U|-|V|+c
$$

Here $d$ counts the independent cycles in the whole graph, and $r$ counts those in the unspecified part. Even two parallel edges can form a cycle. We count cycles in the undirected graph, although lights can still move only downward.

Choose a spanning tree in each component of the unspecified subgraph. There are $r$ unspecified edges outside these trees. First assign their signs arbitrarily. Then fill in the tree edges from the leaves up to the root. Only the root of each component remains to be checked.

Multiply the sign products at all vertices of a component. Each unspecified edge in the component occurs twice. Whether the root passes the check is therefore independent of the $r$ signs we assigned arbitrarily.

**Corollary 1.** If the vertex constraints are consistent, there are exactly $2^r$ static completions. By checking each complete target in turn, we can decide whether any of them is actually reachable. If $r=0$, a single check suffices.

> Here the known values include those of edges that can never be flipped and the outlet value determined by the inlets. An isolated vertex is a component in its own right, and its vertex constraint must still be checked.

## Conversely, what if very few edge values are known?

Again assume that the vertex constraints are consistent. Extend a spanning forest of the unspecified subgraph to a spanning tree of the whole graph. Every edge added must be a designated edge. Of the $d$ edges outside the tree, $r$ are unspecified and the remaining $k=d-r$ are designated.

**Corollary 2. It suffices to check the $k$ designated edges outside the tree.**

Removing a designated tree edge $e$ splits the spanning tree into two parts. No unspecified edge crosses this cut, because each component of the unspecified subgraph is already connected by its own tree. Apart from $e$, every flippable edge crossing the cut is among those $k$ edges.

Multiply all the vertex constraints on the side that does not contain the outlet. Internal factors cancel in pairs, and the fixed signs are known, so the product of the signs across the cut is determined. Once the $k$ edges meet their targets, the remaining edge $e$ must also take its target value. We can check every designated tree edge this way.

### How can we track these few edges directly?

Assign one bit to each edge to be checked. Initialize all bits to zero. Whenever a path traverses one of these edges, flip the corresponding bit.

1. Start with a set containing only the all-zero record. Process one initial light at a time, placing all current records at that light’s starting vertex.
2. Propagate the records from higher layers to lower ones. At a fork, send each record to every permitted destination, updating it whenever it crosses one of the $k$ designated edges. Keep only one copy of identical records arriving at the same vertex.
3. Pass the set of records that reach the outlet to the next initial light. Once all the lights have been processed, check whether the target record occurs.

Each round extends each existing family of paths by exactly one complete path. Each vertex stores at most $2^k$ distinct records. We can choose the less expensive of the two algorithms. If $N$ denotes the length of the input encoding, the running time is bounded above by

$$
\boxed{2^{\min(r,d-r)}\operatorname{poly}(N)}
$$

This result has an interesting implication.

**The problem may be easy when we know enough. It may also be easy when we know little enough.**

Only certain cases between these extremes might harbor difficult search problems. Of course, this upper bound does not yet establish that the middle is necessarily the hardest.

> The target record is the bitwise XOR of the initial and target edge values. Lean verifies the recurrence and, under the stated cut conditions, the equivalence obtained by omitting some observed edges. The argument here establishes how to choose the spanning tree and bounds the running time.

## The product of a set of signs

Work upward from the outlet. For each vertex, compute the set of possible parities of the number of selected edges along a descending path from that vertex to the external endpoint. Each set contains at most two values.

If even one initial light admits paths of both parities, switching its path while keeping all the other lights’ complete paths unchanged will change the product.

If each initial light admits only one parity, the sum of these counts also has a unique parity. Keeping or reversing the initial product according to that parity gives the fixed reading.

Suppose we have $b$ product queries. Label each edge $e$ with a $b$-bit mask $a_e$ indicating which answers change when the edge is flipped. Set $P_{\rm out}=\{0\}$ at the external endpoint, then compute from the bottom up

$$
P_v=\bigcup_{e:v\to w}\{a_e\oplus z:z\in P_w\}.
$$

Starting with the initial reading, successively take the XOR sumset with $P_v$ for each initially lit vertex. At most $2^b$ patterns need to be retained at any stage. A naive implementation requires at most $O((m+n)2^b+n4^b)$ mask operations, each costing polynomial time in the number of bits. **We can answer queries about a fixed number of bits, or even logarithmically many bits, in polynomial time.**

Return to the construction in which only the all-$1$ string is missing. There are $3$ complete terminal configurations for two bits and $16$ for three bits. Projecting them gives $3$ and $7$ distinct readings, respectively. In the four-bit version, the program also found 125 distinct complete terminal states, yielding exactly 15 readings after projection. Thus checking each bit and the products of the corresponding signs can still miss a global constraint.

## Can we count the products that stay fixed without enumerating all terminal states?

Assign each edge a $b$-bit column vector $a_e$ recording which products it changes. At each vertex, choose a reference suffix with contribution $u_v$. For each edge $e:v\to w$ that some initial light can actually traverse, compute

$$
g_e=u_v\oplus a_e\oplus u_w.
$$

A suffix runs from the vertex in question all the way outside the graph. The contribution from outside the graph is zero.

The vector $g_e$ is the difference between two routes for the same light after the same prefix. One takes this edge and then follows the reference suffix from its endpoint. The other takes the reference suffix directly. When we XOR the terms along a complete route, all intermediate suffixes cancel in pairs.

Take a $b$-bit vector $a$ and multiply together the products it selects. Then

$$
\text{The product is fixed}\quad\Longleftrightarrow\quad
\forall e,\quad a\cdot g_e=0\pmod2 .
$$

If one of these terms is $1$, changing the route of that light alone can reverse the combined product. If every term is zero, every route contributes the same amount to the combination as its reference route. Summing the contributions of all initial lights therefore gives a fixed result.

If the deviation matrix has rank $h$, exactly $2^{b-h}$ masks yield constant products, including the empty combination. Distinct masks are counted separately even when they represent the same function.

All linear operations are over the binary field. By convention, the empty product is $+1$.

Two edges can each vary, and their product can vary as well, yet one of the four joint readings may still be missing. Let one initial light choose one of three branches and observe only the first two. We obtain $00,01,10$. No nonempty product is fixed, yet $11$ never occurs.

## A single formula links classical freedom of path choice to quantum coherence

Fix a classical initial state. Let $A$ be the set of internal edges traversed by at least one legal descending path from an initially lit vertex. We restrict attention to this graph. For an edge set $B$, let $C(B)$ denote the binary vector space of its edge subsets in which every vertex has even degree, and write $k(B)=\dim C(B)$. The dimension is zero when there are no cycles.

Encode a positive sign by $0$ and a negative sign by $1$. Starting from the same initial state, read only the internal edges in $S\subseteq A$. Let $r(S)$ denote the affine dimension of the reachable terminal configurations projected onto these edges. We take the dimension over the binary field $\mathbb F_2$.

We can prove that

$$
\boxed{r(S)+k(A\setminus S)=k(A)}
$$

Choose any reachable terminal state $t_0$. Take the bitwise XOR of each other reachable terminal state with it. **The linear span of all these difference vectors is precisely $C(A)$.**

One inclusion is immediate. The outlet value is always the same, and no edge outside $A$ ever changes. The two terminal configurations satisfy the same parity constraint at every vertex, so their difference is an edge set of even degree at every vertex.

For the reverse inclusion, choose one descending edge from each reachable vertex other than the outlet vertex. This gives a tree directed toward the outlet vertex. For each non-tree edge $e:v\to w$, some initial light can reach $v$. Compare two routes for this light with a common prefix ending there. On one route it follows the tree all the way down from $v$. On the other it first takes $e$ and then follows the tree all the way down from $w$. All other initial lights follow identical paths in the two cases. The path decomposition guarantees that both terminal states are reachable. Their difference is precisely the fundamental cycle associated with $e$. Each fundamental cycle contains just one non-tree edge. Once all non-tree edges have been eliminated, no nonempty edge set of even degree at every vertex can remain in the tree. Thus these cycles span the required space. If there are no initial lights, both sides are zero.

Project the cycle space onto $S$. The kernel is exactly the cycle space supported entirely on $A\setminus S$. The dimensions of the image and kernel add up to the total dimension.

> We include only internal edges that can be traversed along descending paths. Parallel edges are indexed separately. With no initial lights, we use the zero-dimensional space.

## How can the same four readings have dimension two in one case and three in another?

All internal edges and the outlet are initially positive. Each of $u,v$ has one negative inlet.

![Read only the three edges drawn in bold. Each source can take either the upper or the lower branch.](Figures/Five-vertex-example.svg)

Each of $u,v$ has one initial light. Each light can take either $a$ or $b$ on its way to $D$. Read the three edges $ua,va,aD$. Denote the first two bits by $x,y$. The third must be $x\oplus y$. The actual readings at termination are precisely

$$
000,\quad011,\quad101,\quad110 .
$$

Over the binary field, $011\oplus101=110$, and $011$ and $101$ are linearly independent, so the dimension is 2. Over the reals, the matrix formed by the last three vectors has determinant 2, so the dimension is 3. The full graph has six edges and five vertices, giving $k(A)=2$. Removing the three observed edges leaves a forest, so $k(A\setminus S)=0$.

Return to the example with three branches. It has two independent cycles, four consistent configurations and three reachable ones. Take any reachable configuration as a reference. The other two give distinct nonzero difference vectors, which are therefore linearly independent over the binary field.

**There is no guarantee that every point in the span is reachable.**

## Two machines use the same correction rule

Once again, take a connected graph with $n$ vertices and $m$ internal edges. Treat the fixed inlets as classical signs. Assign one qubit to each internal edge and one to the sole outlet, all initially in the state $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$.

Let $H$ be the incidence matrix of the vertices and variable edges, with arithmetic over the binary field. Let $b$ be the parity vector of the fixed inlets. The set of all admissible edge configurations is $F=\{x:Hx=b\}$.

**A checks only the local constraints.** At each vertex, perform an ideal measurement of the product of $Z$ operators on its incident edges. These measurements commute. Record only which constraints are violated, obtaining the vector $s=Hx\oplus b$. The measurement does not distinguish edge configurations within the same outcome class or introduce any additional relative phases.

**B resolves every edge.** First measure $Z$ on each edge separately, then compute the same violation vector.

On both machines, the subsequent sequence of edge flips depends only on $s$ and independent random numbers. Apply $X$ operations to flip edges along descending paths. The parity vector $c$ of all flips satisfies $Hc=s$. Thus $x\mapsto x\oplus c$ maps the entire set of configurations with that violation vector bijectively onto $F$. The edges flipped can differ, but the map remains a bijection.

### The same outlet value, different coherence

Compare the edges after correction, discarding the measurement and routing records. Within each class, A preserves a superposition with equal positive amplitudes, while B leaves an equiprobable mixture. Let $K=|F|=2^{m-n+1}$.

$$
|\psi\rangle=\frac{1}{\sqrt K}\sum_{x\in F}|x\rangle,\qquad
\rho_A=|\psi\rangle\langle\psi|,\qquad
\rho_B=\frac{1}{K}\sum_{x\in F}|x\rangle\langle x|.
$$

No set of individual $Z$ readings on the edges can distinguish the two. No classical sign reveals how much coherence A has retained.

**Under the specified ideal preparation and correction rules, the coherent superposition and the ordinary mixture are completely indistinguishable if we observe only a set of edges containing no cycle.**

Here A and B denote two ways to prepare the network. Even with the same information about which vertices are lit, if B can inspect the individual edge values before choosing a path, the vector used in the XOR operation may differ from one input to another.

## A difference emerges only if we see at least one complete cycle

We may operate only on a subset $S$ of the internal edges. We may neither couple them to other edges again nor retrieve external records. Let $k$ be the dimension of the cycle space of the subgraph $(V,S)$ over the binary field. The chosen basis cycles may share edges. If the subgraph has $c$ connected components, counting isolated vertices, then $k=|S|-n+c$. The correction rule depends only on which vertices are lit and on independent random numbers.

> **The trace distance between the two reduced states is exactly $1-2^{-k}$.** Given a single copy of one of the states, chosen with equal prior probabilities, the optimal probability of guessing correctly is $1-2^{-k-1}$.

**Proof.** Subtraction of admissible edge configurations is bitwise XOR. Their difference has even degree at every vertex. After we trace out the unobserved part, cross terms can survive only between configurations that agree on that part. Their possible differences are precisely the even-degree edge sets contained entirely in $S$.

Elimination along a spanning tree in each component gives $g=2^k$ such edge sets. Partition the visible bit strings that can actually occur into classes. The difference of any two strings in the same class is such an edge set. Each class contains $g$ strings. Let $R$ be the total number of strings across all classes. Translation by XOR in the solution set guarantees that every visible string has the same number of completions.

Thus the matrix for A on each class is $J_g/R$, where every entry of $J_g$ is one. The corresponding matrix for B is $I_g/R$. Their difference has one eigenvalue $(g-1)/R$ and $g-1$ eigenvalues equal to $-1/R$ in each class. There are $R/g$ classes. Taking half the sum of the absolute values of all the eigenvalues gives the stated distance. The optimal success probability follows from the [quantum state discrimination theorem](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf#page=5).

### An explicit experiment that attains the bound

Measure $X$ separately on each visible edge. Multiply the readings around each independent cycle. A’s equal-amplitude superposition is invariant under a flip of an entire cycle, so all cycle products must be positive. B gives independent, unbiased cycle products, all positive with probability $2^{-k}$. Guess A if all are positive and B otherwise. This attains the bound exactly.

I repeated the calculation for 40,434 choices of observed edge subsets using exact arithmetic. For labeled connected simple graphs on one to four vertices, I enumerated the choices of outlet, inlet parity vector and subset of visible internal edges. The number of independent visible cycles ranged from zero to three.

> The trace distance is half the trace norm of the difference of the two states. With equal priors, the optimal success probability is half the sum of one and the trace distance. Lean checks the XOR bijection, the partition into classes and the completions. The spectra of the reduced states follow directly from the matrices given here.

## One formula connects the classical and quantum parts

Fix the classical initial state. Let $A$ consist only of the descending internal edges reachable from initially lit vertices. The classical experiment reads $S\subseteq A$. Prepare the quantum experiment separately, holding the internal edges outside $A$ at their initial values and treating them as a fixed boundary. On $A$ and the outlet, prepare either a superposition of all compatible static solutions with equal amplitudes and a common phase or an equiprobable mixture of those solutions. Read only $A\setminus S$. The preparation includes the outlet vertex even if $A$ is empty.

With equal priors and a single copy, set $k=k(A\setminus S)$.

$$
\boxed{P_{\mathrm{opt}}=1-2^{-k-1}}
$$

![Of the edges in the three branches, the observer may operate only on those drawn as solid lines. Counting their independent cycles gives the optimal probability of a correct guess.](Figures/06-Cycles.svg)

By $r(S)+k(A\setminus S)=k(A)$, we may also write

$$
P_{\rm opt}=1-2^{-1-k(A)+r(S)} .
$$

Substituting into the formula, we find that the optimal success probability is $93.75\%$ when three independent cycles are visible and approximately $99.9512\%$ when ten are visible.

The two experiments share the same wiring. The uniform quantum superposition covers the affine hull $t_0+C(A)$, which may include solutions unreachable from the classical initial state. The quantity $r(S)$ measures only the dimension of the affine span and need not equal the logarithm of the number of possible readings. If both experiments observe only $S$, the quantum calculation must use $k(S)$. For example, in the diamond with only vertex $S$ initially lit, the classical reading of a single internal edge can vary, yet observing that edge alone reveals no quantum coherence.

> Here $r(S)$ is the affine dimension over $\mathbb F_2$. The figure holds the two preparation rules fixed and varies the set of edges on which operations are allowed.

## What if there is only one cycle?

After correction, for each visible edge independently, with probability $p$ apply $Z$ once, without telling the observer which edges were affected. We are considering phase noise before measurement. B is already diagonal in the computational basis and remains entirely unchanged. For A, a matrix element between strings that differ in $d$ bits is multiplied by $(1-2p)^d$. When $p=1/2$, the coherence terms vanish completely. At $p=1$ the flips are deterministic and the magnitudes remain unchanged.

If the unique cycle has length $\ell$, each phase flip reverses the sign of the $X$ measurement on the affected edge. The mean cycle product becomes $(1-2p)^\ell$ for A and remains zero for B. The trace distance between the states is

$$
D=\tfrac12\lvert1-2p\rvert^\ell .
$$

Divide the $R$ visible strings into $R/2$ pairs. Within each pair, A and B have identical diagonal entries, and both off-diagonal entries of their difference are $(1-2p)^\ell/R$. The two eigenvalues are negatives of one another. Adding the absolute values of all the eigenvalues across the $R/2$ pairs and dividing by two gives the formula above.

Take a four-edge cycle, with equally likely preparations and just one copy. Ideally, the optimal success probability is 75%. If each edge independently incurs a phase flip with probability 10%, the success probability falls to 60.24%.

$$
P_{\rm opt}=\frac12+\frac{|1-2p|^4}{4}
=\frac12+\frac{0.8^4}{4}=0.6024\qquad(p=0.1).
$$

Now change the routing condition once more. Attach one negative inlet to each of $S,D$ in the four-vertex diamond. Starting with five copies of $|+\rangle$, B measures the sign of every edge. When $S$ is lit, inspect $SL$. If its sign is negative, flip that edge. Otherwise, flip $SR$. Since $S$ has no upstream vertex, it cannot light up again.

When the two outgoing edges have the same sign, $S$ is lit and both cases leave $SL$ positive. When their signs differ, $S$ is unlit, and only half the cases leave a positive sign. The probability that $SL$ is positive is therefore $3/4$. Observing just one edge now suffices to see a difference.

## Cycles that share edges cannot be treated as independent coin tosses

We again choose paths using only information about which vertices are lit and independent random numbers. Each visible edge independently undergoes a phase flip with the same probability $p$. The two preparations are equally likely, and we have only one copy.

Let $C$ be the visible cycle space of dimension $k$. Write $e$ for the vector indicating the edges that actually undergo phase flips. It assigns to each cycle $c$ a bit $\lambda(c)=e\cdot c\bmod 2$. All such linear assignments form the dual space. Denote their probability distribution by $P(\lambda)$. After noise is added to the ideal device A, its cycle readings follow $P$, while those of B are uniform over the $2^k$ assignments. For each observed assignment, the optimal strategy is to guess A if $P(\lambda)>2^{-k}$ and B otherwise.

$$
D=\frac12\sum_\lambda\left|P(\lambda)-2^{-k}\right|
$$

$$
P(\lambda)=2^{-k}\sum_{c\in C}(-1)^{\lambda(c)}(1-2p)^{|c|}.
$$

**Why can no measurement do better?** Within each class of visible strings, the components of the equal-amplitude vector for A’s pure state acquire relative signs $(-1)^{\lambda(c)}$ after the flips. Sign vectors for distinct assignments are mutually orthogonal because a nonzero linear functional takes the values zero and one equally often. After normalization, these vectors form a basis. In this basis, A has conditional spectrum $P$ and B has a uniform spectrum. The trace distance gives the first formula. Taking the expected sign for each cycle and inverting by the orthogonality above gives the second.

Three branches of two edges each give three nonzero cycles, all of length four. Substitution gives $D=3|1-2p|^4/4$. The product of the two basis-cycle signs still corresponds to a four-edge cycle, and the signs are generally correlated.

For example, when $p=1/10$, the probability that both cycle signs are positive is $1393/2500$, and each of the other three outcomes has probability $369/2500$. The trace distance from the uniform distribution is exactly $192/625$.

Alternatively, take a triangle and a four-edge cycle sharing only one vertex. We still use all internal edges for the static preparation. If $p=1/4$, the probability that A gives $(+,-)$ is $(9/16)(15/32)=135/512>1/4$. Guessing A only when all signs are positive is now suboptimal.

**Appendix F · Quantum measurement and coherence**

## In a quantum measurement, can the same definite answer leave different futures?

Prepare the three-qubit state $|G\rangle=(|000\rangle+|111\rangle)/\sqrt 2$. Let $X,Y,Z$ denote the Pauli matrices, with $XXX$ standing for $X\otimes X\otimes X$. The apparatus reports only one sign $q$. The formulas below give the unnormalized post-measurement states. Taking the trace gives the outcome probability. Dividing by that probability, when nonzero, gives the conditional state.

**A measures only the joint observable.** Perform an ideal Lüders measurement of $XXX$. Writing $\Pi_q=(I+qXXX)/2$, we obtain

$$
\mathcal L_q(\rho)=\Pi_q\rho\Pi_q.
$$

**B measures separately.** Measure $X$ at each of the three sites, combine the readings and discard the individual outcomes. Let $R_{abc}$ be the tensor product of the three local projectors $(I+sX)/2$, with $s$ taking the values $a,b,c$ in turn. Then

$$
\mathcal D_q(\rho)=\sum_{abc=q} R_{abc}\rho R_{abc}.
$$

Since $\sum_{abc=q}R_{abc}=\Pi_q$ and all the terms are projectors, for **every** initial state $\rho$ we have

$$
\operatorname{tr}\mathcal L_q(\rho)=\operatorname{tr}\mathcal D_q(\rho).
$$

Yet expanding the update rule for A produces cross terms such as $R_{abc}\rho R_{a'b'c'}$. These terms can survive when two distinct triples of readings have the same product. B has already recorded the triples separately. Forgetting those records afterward does not automatically restore coherence.

| Input $\vert G\rangle$ | A, joint measurement | B, separate measurements followed by aggregation |
| --- | --- | --- |
| First result $q=+1$ | Probability 1 | Probability 1 |
| Post-measurement state | $\vert G\rangle\langle G\vert$ | $(I+XXX)/8$ |
| Purity $\operatorname{tr}(\rho^2)$ | $1$ | $1/4$ |
| Measuring $XXX$ again yields $+1$ | Probability 1 | Probability 1 |
| All three signs agree when each party measures $Z$ instead | Probability 1 | Probability $1/4$ |

## For which subsequent questions can we forget the details of the first measurement?

Let $r,t$ denote two triples of readings and $R_r,R_t$ the corresponding rank-one projectors. Fix the product $q$. In what follows, we compare only triples with this same product.

**For a given initial state.** A and B give the same unnormalized post-measurement state if and only if every distinct pair $r,t$ satisfies $R_r\rho R_t=0$. Sufficiency follows by expanding the sum. For necessity, multiply the difference between the two updates on the left by $R_r$ and on the right by $R_t$. Orthogonality of the projectors leaves precisely the corresponding cross term.

**For a given next question.** Let $0\leq O\leq I$ be the effect operator for an outcome of the next measurement. The two procedures agree for all initial states on the joint probability of first reporting $q$ and then observing this outcome if and only if

$$
R_r O R_t=0\qquad(r\ne t).
$$

Multiply each post-measurement state on the left by $O$ and take the trace. By cyclicity of the trace, the difference is $\operatorname{tr}[\rho(\mathcal L_q(O)-\mathcal D_q(O))]$. A Hermitian operator with zero expectation in every initial state must be the zero operator. The same projection argument as in the preceding paragraph now applies.

If we intend only to read the product again, we can omit the details of the first measurement. If we want the three $Z$ readings next, it matters exactly which coherence terms the first measurement preserved.

We must also ask in which basis a state is diagonal. The density matrix of the input $|000\rangle$ is already diagonal in the $Z$ basis. A and B both report a positive sign with probability $1/2$. Among the runs with a positive result, A leaves the GHZ state with zero relative phase, while B leaves an equal mixture of the four $X$-basis strings with positive product. Switching to $Z$, the probabilities that all three outcomes agree are still $1$ and $1/4$, respectively.

### Two instruments report the same answer. What about the next measurement?

If we are free to change the final measurement as well, can the success probability exceed $7/8$? For the GHZ input with zero relative phase, A leaves $\rho_A=|G\rangle\langle G|$ and B leaves $\rho_B=\Pi_+/4$. Write $\tau=(\Pi_+-\rho_A)/3$. This is a quantum state supported on the orthogonal complement of $|G\rangle$.

We can also prepare B’s output as follows. With probability $1/4$, supply the state left by A. With the remaining probability $3/4$, supply $\tau$. The two instruments are equally likely. For the component they share, a guess of B loses probability mass $1/2$ from A, while a guess of A loses probability mass $1/8$ from B. Any randomized decision loses at least $1/8$. Measuring $Z$ attains this bound.

> Formal proofs cover the equivalence of the grouping masks and the decision for each string under a fixed final measurement. The shared-component argument here gives the upper bound for arbitrary final measurements.

## Why varying only one angle cannot rule out a classical explanation

Consider the following matrix on the subspace spanned by $|000\rangle,|111\rangle$, with all other matrix elements zero.

$$
\rho_{\nu,\phi}=\frac12
\begin{pmatrix}
1 & \nu e^{-i\phi}\\
\nu e^{i\phi} & 1
\end{pmatrix},
\quad 0\leq\nu\leq1.
$$

The two eigenvalues are $(1\pm\nu)/2$. The choice $\nu=1,\phi=0$ gives the GHZ state with zero relative phase, and $\nu=0$ gives an equiprobable incoherent mixture. Multiply the tensor product of the three local projectors by $\rho_{\nu,\phi}$ and take the trace. Setting $\Theta=\alpha+\beta+\gamma$, we obtain

$$
P(a,b,c)=\frac{1+abc\,\nu\cos(\Theta-\phi)}8
$$

When all three instruments measure along equatorial directions, the joint distribution of any two parties is uniform. If the two parties measure $Z$ instead, their readings necessarily agree. **For the equatorial measurements, a fully deterministic product requires $\nu=1$ and an angle difference $\Theta-\phi$ that is an integer multiple of $\pi$.**

If we vary $\alpha$ arbitrarily, set $\beta=-\alpha$ and adjust $\gamma$ independently, we simply have $\Theta=\gamma$. The following classical device reproduces the entire statistical table exactly.

1. In each round, distribute two independent, unbiased random signs $U,V$ generated independently of the settings. Give A the sign $U$, B the sign $V$ and C the sign $UV$.
2. A outputs $a=U$ and B outputs $b=V$. C uses the local angle to bias a coin driven by an independent source of randomness and outputs $c=UV W$, where $P(W=+1\mid\gamma)=[1+\nu\cos(\gamma-\phi)]/2$.
3. For specified $a,b,c$, the first two outcomes have joint probability $1/4$. The third requires $W=abc$. Multiplying the probabilities gives exactly the formula above.

The shared random variables need no information about any future input. Even if $\gamma$ is chosen at the last moment in each round, the procedure requires no communication.

## If four questions are not enough, add four more

Give each party two settings, $0=X,1=Y$. Let $E_{xyz}$ denote the mean product of the three signs for a given combination of settings. Divide the eight combinations into two groups.

$$
\begin{aligned}
M_0&=E_{000}-E_{011}-E_{101}-E_{110},\\
M_1&=E_{001}+E_{010}+E_{100}-E_{111}.
\end{aligned}
$$

For the family of states above, $M_0=4\nu\cos\phi$ and $M_1=4\nu\sin\phi$. Both sums were already used in an early superconducting three-qubit experiment. See [DiCarlo et al., Fig. 4c](https://arxiv.org/abs/1004.4324).

| Preparation | $M_0$ | $M_1$ | Four questions with an even number of $Y$ settings |
| --- | --- | --- | --- |
| $\nu=1,\phi=0$ | 4 | 0 | Each gives the target product |
| $\nu=1,\phi=\pi/2$ | 0 | 4 | All eight outputs are equally likely for each question |
| $\nu=0$ | 0 | 0 | All eight outputs are equally likely for each question |

The pure state in the second row and the mixed state in the third are completely indistinguishable on the four questions with an even number of $Y$ settings. Adding settings with an odd number of $Y$ measurements distinguishes them. More generally, if we know that the measurement axes are the calibrated Pauli axes $X,Y$, then for any three-qubit state

$$
M_0+iM_1=\operatorname{tr}[\rho(X+iY)^{\otimes3}]
=8\langle111|\rho|000\rangle .
$$

This follows because $X+iY=2|0\rangle\langle1|$. It recovers just one complex matrix element and cannot replace full state tomography. When the measurement axes are unknown, this identity alone cannot tell us what state the device contains.

For example, if we ask only the four even-parity questions, every output has the same probability in the second and third rows. Now it suffices to add just one setting, $XXY$. The former state always gives a positive product, while the latter gives either sign with equal probability. A single negative result rules out the former, whereas a positive result is compatible with both preparations.

## The exact boundary for local classical models

Assume that the three parties do not communicate before answering. The shared information is independent of the choice of settings. Each party may use only its local setting, the shared information and a local source of randomness. Once the randomness is fixed, a preassigned table $T=(A_0,A_1,B_0,B_1,C_0,C_1)$ describes the strategy for that round. The six signs admit $64$ assignments.

For any table, $M_0(T),M_1(T)$ can each take only the values $\pm2$. For example, the four signed terms of $M_0$ multiply to $-1$, so either one or three terms must be negative. Mixtures of preassigned tables still satisfy $|M_j|\leq2$. When the four even-parity questions are sampled uniformly, the winning probability in the carry game is $1/2+M_0/8$, bounded above by $3/4$. The parity promise allows the three parties’ settings to be correlated when drawing a question, provided the draw is independent of the hidden table. [Mermin’s original argument](https://doi.org/10.1103/PhysRevLett.65.1838)

For **the specific distribution and these eight settings** of the state family $\rho_{\nu,\phi}$, the two bounds together are also sufficient. Write $C=\nu\cos\phi,\ S=\nu\sin\phi$. Then

$$
\text{Such a local model exists}
\quad\Longleftrightarrow\quad
\max(|C|,|S|)\leq\frac12.
$$

**Construction.** Assign table $T$ the following weight, the same for all settings.

$$
w(T)=\frac{(1+C M_0(T))(1+S M_1(T))}{64}.
$$

When $|C|,|S|\le1/2$, both factors are nonnegative. Fix a setting combination $x$ and the three outputs. Each of the three unused signs can still independently take either value.

$$
\sum_{T:T(x)=(a,b,c)}(1,M_0,M_1,M_0 M_1)
=8(1,abc\,t_0(x),abc\,t_1(x),0).
$$

Here $t_j(x)$ is the coefficient of $E_x$ in $M_j$, taken to be zero if the term is absent. Any other combination of settings introduces at least one unfixed sign. In each cross term, one combination has odd parity and the other even, so again at least one such sign appears only once. Canceling the positive and negative contributions gives the identity above.

## How do we assign a probability to each table?

Fix a setting combination $x$ and three signs $a,b,c$. Exactly eight tables agree with them. Multiply the four components of the preceding sum by $1,C,S,CS$, respectively, add them and divide by $64$ to obtain the total weight of these eight tables.

$$
P(a,b,c\mid x)=
\frac{1+abc[C\,t_0(x)+S\,t_1(x)]}{8}.
$$

As the number of $Y$ settings takes the values $0,1,2,3$, the expression in brackets takes the values $C,S,-C,-S$, respectively. These are exactly the values of $\nu\cos(\Theta-\phi)$ for the four corresponding angle sums.

Summing over the eight outcomes gives $1$, so the weights of all tables also sum to $1$. This explains why the inequalities suffice for this particular distribution. Conversely, if either $|C|$ or $|S|$ exceeds $1/2$, the corresponding $|M_j|$ exceeds $2$.

This construction applies only to the eight measurement settings above, with uniform one-party and two-party marginals. For a general criterion for full correlations, see [Werner and Wolf](https://arxiv.org/abs/quant-ph/0102024).

Thus for states of this family with unknown phase, $\nu>1/\sqrt2$ suffices to guarantee that at least one $|M_j|$ exceeds $2$. The least favorable phase $\phi=\pi/4$ shows that the strict bound is tight. The conclusion does not extend directly to arbitrary noise, quantum states or measurement directions. With finitely sampled data, selecting the larger of $|M_0|,|M_1|$ also requires accounting for statistical uncertainty and multiple comparisons.

> The local model here must use a single distribution over preassigned tables for all eight settings and reproduce every joint outcome probability for the three parties at each setting.

## Different sources of error can be confounded

If both equatorial directions of each instrument are offset by the same angle $\delta_j$ for that instrument, the estimate of the relative phase becomes $\phi-\sum_j\delta_j$. The data above alone cannot distinguish a common angular offset from a change in the source phase.

Suppose each instrument independently flips its own sign with probability $p_j$, independently of the quantum outcomes and settings. The three-party correlation is then multiplied by $\prod_j(1-2p_j)$. For these equatorial measurements, reduced coherence and readout flips can give the same joint statistics. For an ideal input $\nu=1,\phi=0$ and a common flip probability in $[0,1/2]$ for all three parties, we obtain

$$
M_0=4(1-2p)^3,\qquad
M_0>2\ \Longleftrightarrow\
p<\frac{1-2^{-1/3}}2\approx10.315\%.
$$

This bound applies only to the specified readout error model. If errors across the three parties are correlated, for instance if exactly two signs always flip together, the triple product can remain completely unchanged.

### Identical measurement records can still correspond to different futures

If we can also switch to the $Z$ basis, the two devices that first report the product may still give different probabilities of complete agreement. Suppose each $Z$ reading independently flips with probability $p$, independently of the state. For A, all true values agree, so the readings agree only if all are correct or all are wrong. For B, the three true values are independent and uniform, and remain uniform after the flips.

$$
P_{\text{A}}=(1-p)^3+p^3,\qquad P_{\text{B}}=\tfrac14.
$$

The difference is $\tfrac34(1-2p)^2$. At $p=1/2$, even this subsequent test reveals no difference. Ruling out A in a single trial assumes ideal readout.

## Counts for eight settings

Let us repeat the calculation using [the three-photon experiment of Erven et al.](https://doi.org/10.1038/nphoton.2014.50). The counts come from [Table IV of the experimental paper](https://arxiv.org/pdf/1309.1379#page=11). Here $0$ denotes the $R/L$ basis and $1$ the $D/A$ basis. Take $R,D$ as positive and $L,A$ as negative. The digits merely label the settings. The experimental phase origin need not coincide with that of the preceding example.

There were 2,472 coincidence events in total, including 1,232 across the four even-parity settings. For each setting we compute $E=(N_+-N_-)/(N_++N_-)$.

| Setting | Positive product | Negative product | Correlation from counts |
| --- | ---: | ---: | ---: |
| 000 | 277 | 51 | $0.689024$ |
| 001 | 119 | 196 | $-0.244444$ |
| 010 | 117 | 202 | $-0.266458$ |
| 011 | 40 | 236 | $-0.710145$ |
| 100 | 130 | 191 | $-0.190031$ |
| 101 | 48 | 292 | $-0.717647$ |
| **110** | 48 | 240 | $-0.666667$ |
| 111 | 153 | 132 | $0.073684$ |

Take setting $110$, for example. The counts total $8+18+8+14=48$ for a positive product and $56+69+34+81=240$ for a negative product.

$$
E_{110}=\frac{48-240}{48+240}=-\frac{2}{3}.
$$

Substituting the four even-parity values gives $M_0\simeq2.78348$ directly from the tabulated counts. Table IV of the paper reports $2.7720\pm0.0824$. Seven of the eight central values agree with Fig. 8 to four decimal places. For setting $110$, Fig. 8 gives $-0.6552$. The difference from $-0.6667$ exceeds what rounding in the last place can explain. The aggregate figures alone do not establish the cause.

> This recalculation uses public data and retains the experiment’s fair-sampling assumption. The upper bound for fully local models is 2. These counts alone cannot determine the flip rate of each instrument.

**Appendix G · Infinitely many steps and finite evidence**

## Three equivalent statements about a quantum system

Consider a finite-dimensional system with a nonempty finite set of fixed, memoryless quantum channels as operations. Let $P$ be the projector onto the target subspace and set $Q=I-P$. Every operation preserves the target subspace. The sequence of operations is arbitrary but fixed in advance. Earlier environments never couple to the system again. Environmental records are used neither to select subsequent operations nor to postselect samples.

**Proposition.** The following statements are equivalent, with failure probability denoted by $q(\rho)=\operatorname{tr}(Q\rho)$.

1. For every initial state and every infinite sequence of operations, the failure probability tends to zero.
2. No initial state and infinite sequence of operations can keep the failure probability equal to one forever.
3. There exist a positive integer $L$ and a constant $0\le c<1$ such that after any $L$ consecutive steps, the failure probability is at most $c$ times its value before those steps.

### Proof

For a finite word $w$ of operations, denote the composite channel by $\mathcal E_w$. Use the adjoint of this channel to define $B_w=\mathcal E_w^*(Q)$, so that $q(\mathcal E_w(\rho))=\operatorname{tr}(B_w\rho)$. We have $0\le B_w\le I$. Invariance of the target makes the expectation of $B_w$ zero on the target subspace. By positivity, it annihilates that entire subspace. Hence

$$
0\le B_w\le\|B_w\|_\infty Q\le Q.
$$

Thus the failure probability never increases. Statement 1 clearly implies statement 2. Call a word bad if $\|B_w\|_\infty=1$. The largest eigenvalue is attained, so some initial state gives failure with certainty throughout the word. Every prefix of a bad word is also bad.

If there were bad words of every length, finite branching would give an infinite sequence with every prefix bad. At each step, choose a branch admitting arbitrarily long bad extensions. For each prefix, the initial states giving certain failure throughout form a nonempty compact set. These sets are nested as the prefixes grow. Their intersection contains at least one initial state that works for all prefixes, contradicting statement 2. Thus some length $L$ admits no bad word. Taking $c$ to be the maximum of the finitely many norms at that level gives statement 3. Finally, applying statement 3 block by block yields $q(\rho_t)\le c^{\lfloor t/L\rfloor}q(\rho_0)$, proving statement 1. If $c=0$, the failure probability is zero after the first full block.

> The finitely branching tree yields one infinite sequence. Compactness supplies a common initial state. Lean’s Blocks module checks the former argument. The arguments about operators, norms and compactness use pencil-and-paper proofs in finite dimensions.

## What if we can read a record left by the preceding step?

At every step we are free to choose either of two operations. Would the conclusion of the theorem change if we kept just one record for use at the next step?

Take $g,a,b$ as an orthonormal basis, with $g$ as the target. First measure in this basis. Operation A tosses a fair coin only upon reading $a$, then prepares $a$ or $b$ according to the toss. For any other reading, it prepares $g$. Operation B changes only the condition for tossing the coin, now requiring a reading of $b$.

Denote the two probabilities outside the target by $x,y$. If we do not read the coin record, the two updates are

$$
\mathcal E_a(x,y)=(x/2,x/2),\qquad \mathcal E_b(x,y)=(y/2,y/2).
$$

After the first step, the two probabilities remaining outside the target are equal. From the second step onward, whether the next operation specified in advance is A or B, the probability outside the target is exactly halved each time. Thus any two steps specified in advance reduce the failure probability to at most half its initial value.

### Now keep the coin outcome as well

Start in $a$ and apply A first. If the state just prepared was $a$, apply A next. If it was $b$, apply B next. This way, every step reaches the coin-toss branch and the system never enters $g$. We have discarded no samples.

Viewed in isolation, the system has equal probabilities of $a,b$ from the first step onward. If the record is still available when we decide what to do next, we must include it in the state as well.

## How can we make a machine search for this certificate on its own?

Write channel $i$ as $\mathcal E_i(\rho)=\sum_j K_{ij}\rho K_{ij}^\dagger$, where $\sum_j K_{ij}^\dagger K_{ij}=I$.

Let $V_w$ be the subspace consisting of all pure-state directions for which failure remains certain after $w$, together with the zero vector. Set $T=\operatorname{ran}Q$ and start with the empty word, for which $V_\emptyset=T$. Prepending operation $i$ to a word gives

$$
V_{iw}=T\cap\bigcap_j\{v:K_{ij}v\in V_w\}.
$$

Since the success contributions are nonnegative, their sum vanishes exactly when each contribution vanishes. A mixed state cannot achieve zero total success probability by cancellation either. At each level, keep only distinct subspaces maximal under inclusion. Taking preimages preserves inclusion, so this pruning has no effect on subsequent steps.

If all subspaces become zero, this level gives the desired $L$. If the list of nonzero subspaces stabilizes, we can follow the generating actions and successor subspaces to find a cycle that avoids the target forever. The algorithm always terminates. Each subspace at the new level is contained in some subspace at the previous level, since deleting the last step preserves certain failure. Compare the counts by dimension, from highest to lowest. If the counts in the highest dimension agree, inclusion in equal dimension implies equality, so those entries are unchanged. Maximality precludes new entries inside retained ones. Continuing down the dimensions, whenever the list changes, the first count to change must decrease. A fixed-length vector of nonnegative integers cannot decrease indefinitely in lexicographic order.

If $T$ is already the zero subspace, the target contains all states, so take $L=1,c=0$. Otherwise, each nonzero subspace on the list contains a unit vector. If the list is unchanged, start from one subspace and follow the action that generated it to the next subspace. The list is finite, so a subspace must recur. An initial state in the subspace at the start of the repeated segment can avoid the target forever.

Beginning at level one, the first all-zero level gives the shortest positive length $L$. This requires exact tests of inclusion and equality. The program supports real matrices with rational entries scaled by square roots of positive rationals. The target is nonzero and spanned by an initial segment of the coordinate basis.

## How can we compute an upper bound strictly below one?

With $m$ operations, level $L$ contains $m^L$ words. Checking them individually can take time exponential in $L$. If this level has no bad word, all eigenvalues of $I-B_w$ belong to $(0,1]$. Their product is at most the smallest one. Hence

$$
c\ \le\ \max_{|w|=L}\big[1-\det(I-B_w)\big]\ <\ 1.
$$

When every entry of $B_w$ is rational, we can compute this upper bound using rational arithmetic. With arbitrary real parameters, the same step still yields a real upper bound. For example, take the basis $g,b$ with target $g$. Let $r=\sqrt2/2$. From $b$, there is a probability $r$ of remaining in $b$ and a probability $1-r$ of entering the target. The state $g$ is invariant. Then $B=\operatorname{diag}(0,r)$, and the expression above gives exactly $r$. We could also use $3/4$ as an upper bound.

### What if there are infinitely many operations?

Suppose operation $i$ multiplies the probability outside the target by $1-2^{-(i+1)}$, where $i\ge1$. Whichever first step we choose, if the initial state lies entirely outside the target, some probability enters the target. No initial state and sequence can maintain certain failure forever.

Yet starting outside the target and choosing operations $1,2,3,\ldots$ in order, after the first $t$ steps we still have

$$
q_t=\prod_{i=1}^{t}\big(1-2^{-(i+1)}\big)
\ \ge\ 1-\sum_{i=1}^{t}2^{-(i+1)}\ >\ \tfrac12 .
$$

The inequality follows by multiplying one factor at a time. Here we see the role of the assumption that the operation set is finite.

## The two operations in the main text can indeed be realized

Take an orthonormal basis $g,a,b$. For operation $A$ choose $u=a$, and for operation $B$ choose $u=(a+b)/\sqrt2$. Use the following three Kraus operators to define the channel $\rho\mapsto\sum_j K_j\rho K_j^\dagger$.

$$
K_0=|g\rangle\langle g|+|b\rangle\langle a|,\quad
K_1=|g\rangle\langle b|/\sqrt2,\quad
K_2=|u\rangle\langle b|/\sqrt2 .
$$

Direct multiplication gives $\sum_jK_j^\dagger K_j=I$, and the target $g$ is invariant. Reading off the diagonal entries corresponding to $a,b$ gives exactly the two update rules in the main text.

Term by term, $K_0$ sends $a$ to $b$. The operator $K_1$ sends half the probability at $b$ to $g$, and $K_2$ sends the other half to $u$. We evaluate these terms separately and then add them, so the initial coherence between the two basis states $a,b$ does not affect these two diagonal entries.

$$
A(x,y)=(y/2,x),\qquad B(x,y)=(y/4,x+y/4).
$$

Increase the denominator from $d$ to $4d$ and denote the original numerators of the two probabilities by $i,j$. The two integer updates are then

$$
(i,j)\mapsto(2j,4i),\qquad (i,j)\mapsto(j,4i+j).
$$

Start from $a$ and repeatedly apply $A$. After every two steps, only the $a$ component remains outside the target subspace, and its probability has halved. The next step first sends all of it to $b$. Thus the bounds for both odd and even steps are attainable.

Why not just check basis vectors? Consider another operation. Measure in the basis $g,(a+b)/\sqrt2,(a-b)/\sqrt2$. Prepare $b$ only for the second outcome and $g$ otherwise. Starting from either $a$ or $b$, the probability of remaining outside the target after one step is only one half. Starting from $(a+b)/\sqrt2$, however, the system is certain to remain outside after one step.

I compared 4,182 pairs of small rules against an independent graph search and checked the quantum matrices using 780 operation sequences. The results agreed.

The first batch comprised ordered pairs of deterministic maps in dimensions one through four with one fixed target point. The second used the three operations here and two operations that avoid the target when alternated, checking all $5+25+125+625$ words of lengths one through four.

## Which ordering information can we forget?

Suppose a small region contains only finitely many events, and we know which events must precede which others. Each event occurs once. If the updates of any two causally unordered events commute on all reachable states, every ordering consistent with causality gives the same final state.

**Proof.** Compare two orderings. Locate the first event of the second ordering in the first ordering and move it forward one position at a time. It has no prescribed order relative to any event it passes, or at least one ordering would be illegal. Each adjacent swap preserves the result. Once the first events agree, repeat on the remaining events until the orderings coincide.

Here we change only the order of bookkeeping. Changes to measurement settings or physical paths require separate analysis.

Each event here has a specified deterministic update, and the precedence relation is a partial order. When both events are enabled, executing them in either order must be legal. If an additional record affects which later actions are permitted, include it in the state as well.

### What if we let all assignments participate and then measure once?

Prepare an equal-amplitude superposition of $m$-bit assignments and compute the flag bit to obtain $2^{-m/2}\sum_z |z\rangle|F(z)\rangle$. If there are $s$ solutions, directly measuring the flag gives $1$ with probability only $s/2^m$. With a unique solution, that probability is $2^{-m}$.

The labels of distinct assignments are orthogonal, so after projecting onto the component with flag $1$, the squared norm is the sum of the squared amplitudes of those $s$ terms. This step considers only direct measurement of the flag.

Encode the network on a Turing machine tape, storing vertices, edges and signs. Precompute the distances. At each step choose the lowest-indexed vertex at which a correction is possible, then the lowest-indexed available edge. This is an ordinary deterministic algorithm. Each round of scanning and rewriting takes polynomial time, and there are at most $n(n+1)/2$ rounds. If all we want is the output, multiplying the inlet signs once suffices.

If we build the condition “a satisfying assignment is still reachable” into the definition of a legal move, we hide the difficulty of the search in the choice of path.

## Can we test a four-edge cycle and a six-edge cycle together?

Prepare a four-edge cycle and a six-edge cycle by procedure A in Appendix E. Initially, the product of the $X$ readings around each cycle must be positive. Suppose that in the same apparatus and over the same storage time, every edge independently undergoes a phase flip with the same probability $p$. A single phase flip on an edge of a cycle reverses its product. For a cycle of length $\ell$, independence gives the mean product $C_\ell$, yielding a test that requires no prior knowledge of $p$.

$$
C_\ell=(1-2p)^\ell,\qquad C_6^2=C_4^3 .
$$

If the second identity is still violated significantly after controlling for preparation and readout errors, we can rule out this model. Agreement cannot rule out other mechanisms. This proposed experiment has yet to be tested.

Take $p=1/10$, for example. Summing directly according to whether the number of flipped edges is odd or even gives

$$
C_4=\frac{256}{625},\qquad C_6=\frac{4096}{15625}.
$$

Even agreement with both identities need not distinguish $p$ from $1-p$, since both cycles have even length. More generally, if a single fair coin toss in each trial determines whether to flip all edges together, the products around both even cycles are unchanged. Then $C_4=C_6=1$, which also satisfies the identity.

Express the establishment of a fact as a constraint on future experiments. Two different histories produce the same reading now. If we only repeat this reading, we may never be able to distinguish them. If we may change measurement directions, combine records or observe an entire cycle, the histories may yield different predictions.

**Which histories remain forever equivalent under a given set of subsequent experiments? How much of that equivalence survives a change in the accessible region?**

**Verification and references**

## The checks I actually performed

I treated simple graphs and graphs with parallel edges separately. For each partial target, I searched directly for terminal configurations and independently checked the assignment conditions. I also checked the five-layer and four-layer reductions from three-dimensional matching case by case.

| Check | Tests | Discrepancies |
|---|---:|---:|
| Small simple graphs with at most four layers, enumerated | 156,542 | 0 |
| Small graphs allowing parallel edges with at most three layers, enumerated | 444,722 | 0 |
| Additional random tests | 17,100 | 0 |
| Two reductions from three-dimensional matching | 414 | 0 |
| **Total** | **618,778** | **0** |

The random tests included $9\,000$ cases on simple graphs and $8\,100$ on graphs with parallel edges. For three-dimensional matching, each group had two members, giving $207$ instances for each wiring scheme. We required coverage of $X,Y$. Requiring full coverage of $Z$ as well left $193$ instances.

Of the 193 instances with no isolated elements, 175 had a reachable solution. The other 18 admitted a valid static assignment but no legal route to it.

I used a separate batch of targets to check unspecified edges and cycles.

Of 391,078 targets, 14,863 could be completed to a configuration in which all lights were off, yet no legal run could reach such a configuration for that target.

One algorithm enumerated the choices for independent cycles among the unspecified edges. The other tracked only designated non-tree edges. Both agreed with direct search.

For the three-layer counting problem, the program also checked 661 binary matrices and the corresponding 589 perfect matchings individually.

> These batches may overlap. The enumerations and random checks apply to the ranges stated. The general conclusions rely on the proofs in the respective sections.

## What exactly have we proved?

**Branches and histories.** Given legal histories and final readings, Questions verifies that the general formula is equivalent to the answer set being the specified singleton. The same module checks the counting argument for distinct labels recoverable from memory upon return to the base point. Branches uses prescribed label transformations. The formula for the complex argument explains how roots vary continuously along a closed path.

**Readings and records.** Facts, Records, FinalAndVisible, Stability and LogicBridge check reachability, closed sets, pathwise stabilization, uniform deadlines and permanent distinguishability. FactsComparison defines reachability independently and is imported separately. ReadingExamples checks two examples, filtering candidates using slips of paper and writing on a two-cell tape.

**Sign networks.** EdgeLift checks the correspondence between actual edge configurations and lit vertices. Paths and Plan handle complete paths and flip counts, respectively. Lengths and Timed address lengths and rules for selecting lights. Matching, TimedMatching, MatchingBounds and Farthest concern the five-layer wiring. The integer flow algorithms, matching in graphs with few layers, counting complexity, spanning tree selection and running times still require the pencil-and-paper arguments in the appendices.

**Quantum models.** Quantum and SingleShot check finite matrices and three-bit discrimination. Coherence checks XOR and grouping. Blocks checks the finite-branching argument and the integer recurrences. The arguments for operator positivity, compactness, the spectra of reduced states and optimal measurements appear in the corresponding proofs.

**How can I look up a proposition?** The proof index in the web edition is searchable by Chinese text, theorem name or file name. Selecting a declaration reveals its interpretation, actual Lean type, source code and axiom dependencies. Different lemmas may support the same conclusion.

> The 28 Lean source files were checked in two groups, with 279 public declaration entries in total. Each group defines a declaration named Facts.join. The count includes auxiliary lemmas. There are also 18 boundary tests.

## Which ideas have precedents?

### Branches and Final States

For the permutation of complex roots along a loop, see MIT’s [Geometry of Function Fields](https://ocw.mit.edu/courses/res-18-012-algebra-ii-student-notes-spring-2022/mit18_702s22_lec28.pdf#page=3). For the different quantifiers in “eventually stable” and “fixed forever once reached,” see CMU’s [lecture notes on model checking](https://www.cs.cmu.edu/~aldrich/courses/654-sp09/slides/21-model-checking.pdf#page=72).

Jie Fan, [Logics of Strong Noncontingency](https://arxiv.org/abs/1505.03950), Definition 3 and Proposition 20. Here we distinguish properties of a given transition from properties of the relation as a whole.

### Matching and flows

See Cook’s account of [P versus NP](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf#page=5), MIT’s lecture notes on [three-dimensional matching](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/f2829e57caade7e7f21d765b8e7b9058_MIT6_046JS15_lec16.pdf#page=5) and [integer flows](https://ocw.mit.edu/courses/6-854j-advanced-algorithms-fall-2005/8346e77d563c80b0ae714a21bc9a4541_max_flow_dff.pdf#page=7), and Edmonds’ [matching algorithm for general graphs](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/paths-trees-and-flowers/08B492B72322C4130AE800C0610E0E21).

For optimality of minimum-cost flows and shortest augmenting paths, see Jeff Erickson’s [Minimum-Cost Flows](https://courses.grainger.illinois.edu/cs473/fa2024/notes/G-mincostflow.pdf#page=3). For the result used to count perfect matchings in bipartite graphs, see L. G. Valiant, [The Complexity of Computing the Permanent](https://www.math.cmu.edu/users/af1p/Teaching/MCC17/Papers/permanent.pdf), 1979.

In [Network Formulations of Mixed-Integer Programs, Section 3](https://www.math.uwaterloo.ca/~bico/bellairs/network.pdf#page=4), Conforti et al. study integer flows with capacities and vertex supplies and demands. Merely requiring even flow on a designated subset of arcs can make deciding feasibility NP-complete.

In Appendix A of [Density Matters](https://arxiv.org/pdf/2601.03129#page=5), Bentert et al. discuss the difficulty of restricting flow to 0 or 2 on only some arcs. Here we also require descending paths to start at initial lights and satisfy the final-value constraints on individual edges.

## Measurement, evolution and discrimination

**Networks.** Fraenkel and Yesha’s [Theory of Annihilation Games—I](https://www.sciencedirect.com/science/article/pii/0095895682900582) studies two-player games in which pieces move and annihilate on contact. Wimmel and Wolf give [the relation between firing counts and reachability in acyclic Petri nets](https://arxiv.org/pdf/1208.2159#page=3). Here we study the edge values left by a run.

**Three-party correlations.** The [equatorial GHZ correlation formula](https://arxiv.org/pdf/1102.0330#page=1) of Branciard and Gisin relates the sum of the three angles to the mean product. For the upper bound on local models, see [Mermin](https://doi.org/10.1103/PhysRevLett.65.1838). For a full-correlation criterion with two settings, see [Werner and Wolf](https://arxiv.org/abs/quant-ph/0102024).

**Three-party experiments.** The three-qubit experiment of [DiCarlo et al.](https://arxiv.org/abs/1004.4324) used two groups of correlations. The three-photon experiment of [Erven et al.](https://doi.org/10.1038/nphoton.2014.50) supplied the counts. [Table IV of the preprint](https://arxiv.org/pdf/1309.1379#page=11) lists the event counts cell by cell for all eight settings.

**State updates and discrimination.** For ideal projections, the effect of ignoring individual readings, and post-measurement states, see the [lecture notes on quantum measurement](https://bernevig.lab.princeton.edu/teaching/phy505-week05.pdf#page=9) and [Heinosaari and Wolf](https://arxiv.org/abs/1005.5659). Discrimination with equal priors uses Watrous, [The Theory of Quantum Information, Theorem 3.4](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf#page=5).

**Evolution.** For recurrence and equilibration, see [Gogolin and Eisert](https://arxiv.org/abs/1503.07538). For invariance of the target subspace and probability-one reachability under all schedules, see [Ying and Ying, Theorem 3.10, part 2](https://arxiv.org/pdf/1406.6146#page=7). For subspace analysis of nonterminating inputs, see [Li, Yu and Ying](https://arxiv.org/abs/1201.0891).

**Branches and Final States**

## Contents

| Part | Topic | Pages |
| --- | --- | ---: |
| Main text | $F(x,\pi)=f(x)$? | 1–3 |
| Main text | Who fills in the index that selects the branch? | 4–8 |
| Main text | When does a machine that never halts turn in its answer? | 9–12 |
| Main text | The reading eventually stabilizes along every history, yet we may be unable to declare it fixed | 13–16 |
| Main text | We can even have the machine write the wrong answer at the outset | 17–22 |
| Main text | Quantum mechanics really does present a stranger case | 23–28 |
| Main text | We can turn a question about the infinite future into a search for finite mathematical evidence | 29–31 |
| Main text | What if all of spacetime works this way? | 32 |
| Appendix A | Branches and readings | 33–36 |
| Appendix B | Runs and terminal states | 37–47 |
| Appendix C | Three-dimensional matching and step counts | 48–53 |
| Appendix D | Designated edges and counting | 54–61 |
| Appendix E | Unspecified edges, products, and cycles | 62–72 |
| Appendix F | Quantum measurement and coherence | 73–80 |
| Appendix G | Infinitely many steps and finite evidence | 81–87 |
| End matter | Verification and references | 88–91 |
