/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Lattice.Nat

/-!
# An isolated maximum for Rosen's sequence

Start with 0 and 1. Append the smallest integer n for which the current
prefix has fewer than n unordered pairs with sum at most n. Count pairs
with a zero and positive diagonal pairs, but exclude the pair (0, 0).
Write R(n) for the corresponding count over the whole sequence.

The maximum of R(n)/n on positive integers is 7/6. Only n = 6 attains
it. At every other positive integer the gap exceeds 1/600000. This gives
a bound for the limit superior strictly below the maximum. The limit
inferior is 1. Neither convergence to 1 nor the fourth-root error bound
in Erdős problem 954 follows from these claims.

The four definitions are those of Formal Conjectures, revision
c92e9b90b5f9d2f433d49516ab938480f6260764, with revised imports and new
statements. This independent module imports only Mathlib. The declaration
bodies below the definitions are placeholders for comparison with the
proofs in Erdos954.lean.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos954

/-- `pairCount a m n` is the number of pairs `(i, j)` with `0 ≤ i ≤ j ≤ m`, `1 ≤ j` and
`a i + a j ≤ n`. -/
def pairCount (a : ℕ → ℕ) (m n : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n).card

/-- Stage `k` of the construction of Rosen's sequence: `rosenAux k i = a_i` for `i ≤ k + 1`.

Stage `0` holds `a_0 = 0` and `a_1 = 1` (the value `1` at the unused indices `i ≥ 2` is a
placeholder). Stage `k + 1` appends `a_{k+2}`, the least `n` such that the number of pairs
`(i, j)` with `0 ≤ i ≤ j ≤ k + 1`, `1 ≤ j` and `a_i + a_j ≤ n` is less than `n`. This count is
below `(k + 2) ^ 2`, so the set is nonempty and `sInf` is a genuine minimum. -/
noncomputable def rosenAux : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 0 then 0 else 1
  | k + 1 => fun i =>
      if i = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} else rosenAux k i

/-- Rosen's sequence $a_0=0$, $a_1=1$, $a_{k+1}=\min\{n : \#\{(i,j) : 0\le i\le j\le k,\ j\ge 1,
a_i+a_j\le n\} < n\}$. It begins $0,1,3,5,9,13,17,24,31,38,45,\ldots$ -/
noncomputable def rosen (k : ℕ) : ℕ := rosenAux k k

/-- The number of solutions of $a_i+a_j\le x$ with $0\le i\le j$ and $j\ge 1$, over the whole
sequence `rosen`. The sequence is strictly increasing with `rosen 0 = 0`, so `rosen j ≥ j`.
Hence a pair with `rosen i + rosen j ≤ x` has `j ≤ x`, and counting the pairs with `j ≤ x`
counts all solutions. -/
noncomputable def solutionCount (x : ℕ) : ℕ := pairCount rosen x x

/-- The selected sequence starts at 0 and 1, increases strictly, and always
chooses the first deficit, including for the initial prefix consisting of 0. -/
theorem rosen_spec :
    rosen 0 = 0 ∧ rosen 1 = 1 ∧ StrictMono rosen ∧
    ∀ k : ℕ, pairCount rosen k (rosen (k + 1)) < rosen (k + 1) ∧
      ∀ m : ℕ, m < rosen (k + 1) → m ≤ pairCount rosen k m := by
  sorry

/-- The finite count is the cardinality of exactly the full set of eligible
index pairs. In particular, membership has no index cutoff. -/
theorem count_spec (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card = solutionCount n ∧
      ∀ i j : ℕ, (i, j) ∈ S ↔ i ≤ j ∧ 1 ≤ j ∧ rosen i + rosen j ≤ n := by
  sorry

/-- The count is at least n, also at zero. -/
theorem lower_bound (n : ℕ) : n ≤ solutionCount n := by
  sorry

/-- The sharp upper bound in integer arithmetic, valid also at zero. -/
theorem seven_sixths (n : ℕ) : 6 * solutionCount n ≤ 7 * n := by
  sorry

/-- Seven pairs have sum at most six. -/
theorem at_six : solutionCount 6 = 7 := by
  sorry

/-- Six is the only positive argument attaining the upper bound. -/
theorem equality_iff (n : ℕ) (hn : 0 < n) :
    6 * solutionCount n = 7 * n ↔ n = 6 := by
  sorry

/-- The set of ratios over positive integers has greatest element 7/6. -/
theorem maximum_ratio :
    IsGreatest {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = (solutionCount n : ℝ) / n} (7 / 6) := by
  sorry

/-- Every other ratio lies strictly below 233333/200000. -/
theorem ratio_separated (n : ℕ) (hn : 0 < n) (hne : n ≠ 6) :
    (solutionCount n : ℝ) / n < (7 : ℝ) / 6 - 1 / 600000 := by
  sorry

open Filter

/-- The lower limit of the ratios is one. -/
theorem liminf_ratio :
    liminf (fun n : ℕ => (solutionCount n : ℝ) / n) atTop = 1 := by
  sorry

/-- The upper limit of the ratios is strictly below their global maximum. -/
theorem limsup_ratio :
    limsup (fun n : ℕ => (solutionCount n : ℝ) / n) atTop ≤ 233333 / 200000 := by
  sorry

end Erdos954
