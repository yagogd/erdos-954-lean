# An isolated maximum for Rosen’s sequence

**A partial result on [Erdős problem 954](https://www.erdosproblems.com/954), formalized in Lean 4.** For positive integers $n$, the largest value of $R(n)/n$ is $7/6$. It occurs only at $n=6$. Every other positive integer satisfies

$$
1 \le \frac{R(n)}{n} < \frac{7}{6}-\frac{1}{600000} = \frac{233333}{200000}.
$$

The [main theorems](Erdos954.lean) also give $\liminf_{n\to\infty} R(n)/n=1$ and $\limsup_{n\to\infty} R(n)/n\le 233333/200000$. Whether $R(n)/n\to1$ and whether $R(n)-n=O_\varepsilon(n^{1/4+\varepsilon})$ for every $\varepsilon>0$ **remain open**.

## What is counted?

Start with $a_0=0$ and $a_1=1$. For $k\ge 1$, choose $a_{k+1}$ as the least nonnegative integer $n$ for which fewer than $n$ pairs satisfy

$$
0\le i\le j\le k,\qquad j\ge 1,\qquad a_i+a_j\le n.
$$

$R(n)$ counts such pairs over the whole sequence, dropping $j\le k$. This is the convention in [Erdős (1977), p. 71](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=29) and the [corrected discussion](https://www.erdosproblems.com/forum/thread/954). At $n=6$ the seven pairs of values are $(0,1),(0,3),(0,5),(1,1),(1,3),(1,5),(3,3)$.

## Check the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The last command replays the project and its imports in a fresh kernel environment.

```sh
lake exe cache get Erdos954
lake build
lake env leanchecker --fresh Erdos954
```

The project pins Lean 4.37.0 and [all dependencies](lake-manifest.json). In the namespace `Erdos954`, `rosen_spec` verifies the greedy rule and `count_spec` the unrestricted count. See `seven_sixths`, `equality_iff`, `optimal`, `maximum_ratio`, `ratio_separated`, `liminf_ratio` and `limsup_ratio`. Only `propext`, `Classical.choice` and `Quot.sound` appear in their axiom dependencies.

For Palomar, [Challenge.lean](Challenge.lean) independently states ten results using only Mathlib. Its intentional `sorry` placeholders specify the goals in the [Comparator configuration](comparator.json). The solution module [Erdos954](Erdos954.lean) and its proof dependencies contain no placeholders and never import the challenge. To build both modules, run `lake build Challenge Erdos954` and expect warnings only in the challenge.

## Proof outline

At a positive sequence term $y$, the pair $(0,y)$ fills a deficit of one, giving $R(y)=y$. Since $R(t)\ge t$, at most $y-t$ pairs have sums in $(t,y]$. Weighting these inequalities by differences of square roots controls the number of terms in short intervals.

[Packed integer arithmetic](Erdos954/Prefix.lean) verifies 1,600 positive terms and proves the finite bound through 1,012,028. For larger $n$, put $s=n-y$ with $y$ the last term at most $n$. [Exterior estimates](Erdos954/Bounds.lean) leave $3y<100s<32y$. [Comparing rows of pairs](Erdos954/Rows.lean) at three cutoffs reduces this range to four real parameters. [The checker](Erdos954/Checker.lean) verifies that [14,034 boxes](Erdos954/Certificate.lean) cover the region. Each box is impossible or admits an estimate throughout. [Summation](Erdos954/Central.lean) gives the uniform gap.

## Related research

[Inverse Erdős–Fuchs estimates and extremal gaps in additive sequences](https://hexagonmath.org/2612.11532) (Yago García-Argüelles, Hexagon) uses the same pair count for any strictly increasing sequence of nonnegative integers starting at zero. It shows how bounds on $R(n)-n$ limit the size and frequency of gaps between consecutive terms. The paper comes with a separate Lean 4 project.

## Prior work and provenance

[Dominik-O22](https://github.com/Dominik-O22/erdos954-lean) proved an eventual factor of 1.95. [Javi Lopez](https://github.com/Javilop/erdos-954-rosen/tree/08699bcd09e90d282cb800d372a9ef97fa2f5736) proved a uniform factor of $\sqrt{2}$. The [Erdős Problem a Day review](https://www.erdosproblemaday.com/submission/h8s78e) observed the maximum at 6 through $10^9$. [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-954-rosen-sequence/proof/) proved a uniform factor of $5/4$ and a limit superior at most $1.247$, [formalized by Farzan Ahmed Hossain with Claude](https://github.com/1337isnot1337/solved-conjectures/blob/f340a6aca5b6286cc12b983e7a606b575ee6c000/results/erdos-954-rosen-sequence/FORMALIZATION.md).

[Definitions.lean](Erdos954/Definitions.lean) uses the four definitions from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/c92e9b90b5f9d2f433d49516ab938480f6260764/FormalConjectures/ErdosProblems/954.lean). [Sequence.lean](Erdos954/Sequence.lean) adapts proofs by Lopez, including arguments credited to DavidS416 and jgabel27. Both files include the applicable license notices.

OpenAI Codex contributed to the mathematics, certificate search, Lean proofs, checks and writing. Floating-point search proposed witnesses. Lean checks the stored integers with `decide +kernel` and proves that the tests imply the bound. Reproduction requires no search program or external solver. [Project metadata](formalization.yaml) records the source relationships, use of AI and scope of the checks. No independent human review is claimed.

The project uses the [Apache License 2.0](LICENSE). The adapted portions credited to Javi Lopez retain their MIT notice in [Sequence.lean](Erdos954/Sequence.lean).
