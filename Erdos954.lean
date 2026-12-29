module

public import Erdos954.Central

@[expose] public section

/-!
# The isolated maximum of Rosen's pair count (Erdős problem 954)

The sequence includes 0. Pairs are unordered, with positive diagonal
pairs included and (0, 0) omitted. The count divided by n attains its
maximum 7/6 only at n = 6, and the other ratios are uniformly smaller.
The upper bound on the limit superior leaves convergence to 1 open.
-/

namespace Erdos954

set_option autoImplicit false

/-- The sequence really takes the first deficit of the preceding prefix. -/
theorem rosen_spec :
    rosen 0 = 0 ∧ rosen 1 = 1 ∧ StrictMono rosen ∧
    ∀ k : ℕ, pairCount rosen k (rosen (k + 1)) < rosen (k + 1) ∧
      ∀ m : ℕ, m < rosen (k + 1) → m ≤ pairCount rosen k m :=
  ⟨rosen_zero, Max.Discrete.one_mark, rosen_strict, first_deficit⟩

/-- There is no upper bound on the indices in the membership criterion. -/
theorem count_spec (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card = solutionCount n ∧
      ∀ i j : ℕ, (i, j) ∈ S ↔ i ≤ j ∧ 1 ≤ j ∧ rosen i + rosen j ≤ n :=
  ⟨Max.pairs n, Max.card_pairs n, fun _ _ => Max.mem_pairs⟩

theorem lower_bound (n : ℕ) : n ≤ solutionCount n := Max.covers n

/-- Cross multiplication avoids natural-number division. -/
theorem seven_sixths (n : ℕ) : 6 * solutionCount n ≤ 7 * n :=
  (Max.Band.certified n).2.1

theorem at_six : solutionCount 6 = 7 := Max.at_six

theorem equality_iff (n : ℕ) (hn : 0 < n) :
    6 * solutionCount n = 7 * n ↔ n = 6 := by
  rw [(Max.Band.certified n).2.2, or_iff_right hn.ne']

/-- The set of admissible real constants is exactly [7/6, ∞). -/
theorem optimal (C : ℝ) :
    (∀ n : ℕ, 0 < n → (solutionCount n : ℝ) ≤ C * n) ↔ (7 : ℝ) / 6 ≤ C := by
  constructor
  · intro h
    have hh := h 6 (by decide)
    rw [at_six] at hh
    norm_num at hh
    linarith
  · intro h n _
    have hh : 6 * (solutionCount n : ℝ) ≤ 7 * (n : ℝ) := by
      exact_mod_cast seven_sixths n
    linarith only [hh, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

/-- The maximum is attained on the positive integers. -/
theorem maximum_ratio :
    IsGreatest {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = (solutionCount n : ℝ) / n} (7 / 6) := by
  constructor
  · exact ⟨6, by decide, by rw [at_six]; norm_num⟩
  · rintro r ⟨n, hn, rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))]
    exact (optimal (7 / 6)).mpr le_rfl n hn

/-- A uniform gap away from the maximizer, with no asymptotic assumptions. -/
theorem separated (n : ℕ) (hn : 0 < n) (hne : n ≠ 6) :
    200000 * solutionCount n < 233333 * n :=
  Max.Band.separated n hn hne

theorem ratio_separated (n : ℕ) (hn : 0 < n) (hne : n ≠ 6) :
    (solutionCount n : ℝ) / n < (7 : ℝ) / 6 - 1 / 600000 := by
  have hh : 200000 * (solutionCount n : ℝ) < 233333 * (n : ℝ) := by
    exact_mod_cast separated n hn hne
  rw [div_lt_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))]
  linarith only [hh]

open Filter

private theorem lower_tail :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (solutionCount n : ℝ) / n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ)), one_mul]
  exact_mod_cast lower_bound n

private theorem upper_tail :
    ∀ᶠ n : ℕ in atTop, (solutionCount n : ℝ) / n ≤ 233333 / 200000 := by
  filter_upwards [eventually_gt_atTop (6 : ℕ)] with n hn
  exact (ratio_separated n (by omega) hn.ne').le.trans (by norm_num)

/-- Every positive sequence term is a contact and the terms are unbounded. -/
theorem liminf_ratio :
    liminf (fun n : ℕ => (solutionCount n : ℝ) / n) atTop = 1 := by
  apply le_antisymm
  · refine liminf_le_of_le ⟨1, lower_tail⟩ ?_
    intro b hb
    obtain ⟨k, hk⟩ := eventually_atTop.1 hb
    have h : k + 1 ≤ rosen (k + 1) := rosen_strict.id_le _
    have hp : (0 : ℝ) < rosen (k + 1) := by
      exact_mod_cast (show 0 < rosen (k + 1) by omega)
    have hcontact := hk (rosen (k + 1)) (by omega)
    rw [Max.pin, div_self hp.ne'] at hcontact
    exact hcontact
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ upper_tail) lower_tail

/-- The isolated maximum cannot be approached along a sequence tending to infinity. -/
theorem limsup_ratio :
    limsup (fun n : ℕ => (solutionCount n : ℝ) / n) atTop ≤ 233333 / 200000 :=
  limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ lower_tail) upper_tail

end Erdos954
