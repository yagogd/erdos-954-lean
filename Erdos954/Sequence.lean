module

public import Erdos954.Definitions

@[expose] public section

set_option autoImplicit false

/- Portions of this file adapt the reset, triangle, row and gap arguments of
   Javi Lopez, erdos-954-rosen, revision 08699bcd09e90d282cb800d372a9ef97fa2f5736.
   The MIT notice is reproduced below.

MIT License

Copyright (c) 2026 Javi Lopez

Permission is hereby granted, free of charge, to any person obtaining a copy of
this software and associated documentation files (the "Software"), to deal in
the Software without restriction, including without limitation the rights to
use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of
the Software, and to permit persons to whom the Software is furnished to do so,
subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS
FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN
CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/-!
# Resets of Rosen's sequence

The first uncovered integer for the old prefix is short by exactly one pair.
The newly allowed index supplies precisely that pair, with the zero term.
-/

section

namespace Erdos954

open Finset

theorem rosen_zero : rosen 0 = 0 := by
  simp [rosen, rosenAux]

private theorem aux_old (k i : ℕ) (hi : i ≠ k + 2) :
    rosenAux (k + 1) i = rosenAux k i := by
  simp only [rosenAux, hi, ite_false]

/-- At stage k only the entries through k + 1 are part of the prefix. -/
private theorem aux_prefix (k i : ℕ) (hi : i ≤ k + 1) :
    rosenAux k i = rosen i := by
  induction k generalizing i with
  | zero =>
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;> simp [rosen, rosenAux]
  | succ k ih =>
    by_cases h : i = k + 2
    · subst i
      exact (aux_old (k + 1) (k + 2) (by omega)).symm
    · rw [aux_old k i h]
      exact ih i (by omega)

private theorem aux_count (k x : ℕ) :
    pairCount (rosenAux k) (k + 1) x = pairCount rosen (k + 1) x := by
  unfold pairCount
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  simp only [mem_product, mem_range] at hp
  rw [aux_prefix k p.1 (by omega), aux_prefix k p.2 (by omega)]

private theorem count_zero (x : ℕ) : pairCount rosen 0 x = 0 := by
  simp [pairCount]

/-- Local change to Lopez's Reset.lean: make the minimum criterion public. -/
theorem first_deficit (k : ℕ) :
    pairCount rosen k (rosen (k + 1)) < rosen (k + 1) ∧
    ∀ x : ℕ, x < rosen (k + 1) → x ≤ pairCount rosen k x := by
  cases k with
  | zero =>
    have one : rosen 1 = 1 := by simp [rosen, rosenAux]
    simp only [Nat.zero_add, one, count_zero]
    refine ⟨Nat.zero_lt_succ 0, ?_⟩
    intro x hx
    omega
  | succ k =>
    let S := {n : ℕ | pairCount rosen (k + 1) n < n}
    have hS : S.Nonempty := by
      refine ⟨(range (k + 2) ×ˢ range (k + 2)).card + 1, ?_⟩
      exact Nat.lt_succ_of_le (card_filter_le _ _)
    have hnext : rosen (k + 2) = sInf S := by
      unfold rosen
      rw [aux_old (k + 1) (k + 2) (by omega)]
      simp only [rosenAux, ite_true]
      apply congrArg sInf
      ext n
      simp only [S, Set.mem_ofPred_eq, aux_count]
    rw [hnext]
    refine ⟨Nat.sInf_mem hS, ?_⟩
    intro x hx
    by_contra h
    exact (Nat.not_le_of_lt hx) (Nat.sInf_le (s := S) (Nat.lt_of_not_ge h))

/-- The prefix through index k covers every threshold below the next mark. -/
theorem rosen_covers (k x : ℕ) (hx : x < rosen (k + 1)) :
    x ≤ pairCount rosen k x :=
  (first_deficit k).2 x hx

private theorem next_pos (k : ℕ) : 0 < rosen (k + 1) :=
  Nat.zero_lt_of_lt (first_deficit k).1

private noncomputable def admissible (k x : ℕ) : Finset (ℕ × ℕ) :=
  (range (k + 1) ×ˢ range (k + 1)).filter fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x

private theorem count_mono {k l x y : ℕ} (hk : k ≤ l) (hx : x ≤ y) :
    pairCount rosen k x ≤ pairCount rosen l y := by
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_product, mem_range] at hp ⊢
  omega

private theorem old_count (k : ℕ) :
    pairCount rosen k (rosen (k + 1)) + 1 = rosen (k + 1) := by
  have hp := next_pos k
  have hdef := (first_deficit k).1
  have hprev := rosen_covers k (rosen (k + 1) - 1) (by omega)
  have hlo := hprev.trans (count_mono (Nat.le_refl k) (Nat.sub_le _ _))
  omega

/-- At the new threshold a pair using index k + 1 must have first index zero. -/
private theorem insert_zero_pair (k : ℕ) :
    admissible (k + 1) (rosen (k + 1)) =
      insert (0, k + 1) (admissible k (rosen (k + 1))) := by
  ext ⟨i, j⟩
  simp only [admissible, mem_filter, mem_product, mem_range, mem_insert, Prod.mk.injEq]
  constructor
  · intro h
    by_cases hj : j = k + 1
    · left
      subst j
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ i =>
        have := next_pos i
        omega
    · right
      omega
  · rintro (⟨rfl, rfl⟩ | h)
    · rw [rosen_zero]
      omega
    · omega

/-- The pair count equals the threshold at each selected mark. -/
theorem rosen_pin (k : ℕ) : pairCount rosen k (rosen k) = rosen k := by
  cases k with
  | zero => rw [count_zero, rosen_zero]
  | succ k =>
    have h : (0, k + 1) ∉ admissible k (rosen (k + 1)) := by
      simp [admissible]
    change (admissible (k + 1) (rosen (k + 1))).card = _
    rw [insert_zero_pair, card_insert_of_notMem h]
    exact old_count k

theorem rosen_strict : StrictMono rosen := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := (first_deficit k).1
  cases k with
  | zero =>
    rw [rosen_zero]
    exact next_pos 0
  | succ k =>
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt hle) with hlt | heq
    · have hcov := rosen_covers k _ hlt
      exact (Nat.not_le_of_lt h) (hcov.trans (count_mono (Nat.le_succ k) le_rfl))
    · rw [heq, rosen_pin] at h
      exact (Nat.lt_irrefl _) h

end Erdos954

end

/-! Triangular windows in the index plane of a sequence with the Rosen resets. -/

section
open Finset
namespace Erdos954

def wedge (j : ℕ) : Finset (ℕ × ℕ) :=
  (range j).biUnion fun t => (range (t+1)) ×ˢ ({t} : Finset ℕ)

theorem mem_wedge {j : ℕ} {p : ℕ × ℕ} :
    p ∈ wedge j ↔ p.2 < j ∧ p.1 ≤ p.2 := by
  rcases p with ⟨x,y⟩
  simp [wedge, and_comm]

theorem wedge_size (j : ℕ) : 2 * (wedge j).card = j*(j+1) := by
  have hd : (↑(range j) : Set ℕ).PairwiseDisjoint
      (fun t => (range (t+1)) ×ˢ ({t} : Finset ℕ)) := by
    intro a _ b _ hab
    refine disjoint_left.mpr ?_
    intro p hp hq
    have e := mem_singleton.mp (mem_product.mp hp).2
    have f := mem_singleton.mp (mem_product.mp hq).2
    exact hab (e.symm.trans f)
  unfold wedge
  rw [card_biUnion hd]
  simp only [card_product, card_range, card_singleton, mul_one]
  clear hd
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

def region (a : ℕ → ℕ) (k y : ℕ) : Finset (ℕ × ℕ) :=
  ((range (k+1)) ×ˢ (range (k+1))).filter fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ y

theorem mem_region {a : ℕ → ℕ} {k y : ℕ} {p : ℕ × ℕ} :
    p ∈ region a k y ↔
      p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ k ∧ a p.1 + a p.2 ≤ y := by
  simp only [region, mem_filter, mem_product, mem_range]
  omega

theorem triangle_upper {a : ℕ → ℕ} (h0 : a 0 = 0)
    (hcover : ∀ k x : ℕ, x < a (k+1) → x ≤ pairCount a k x)
    (j : ℕ) : 2 * a j ≤ j*(j+1) := by
  cases j with
  | zero => simp [h0]
  | succ j =>
    by_cases h : a (j+1) = 0
    · simp [h]
    let x := a (j+1)-1
    have hx : x < a (j+1) := by unfold x; omega
    have hf : x ≤ (region a j x).card := hcover j x hx
    have hs : insert (0,0) (region a j x) ⊆ wedge (j+1) := by
      intro p hp
      rcases mem_insert.mp hp with he|hr
      · subst p
        simp [mem_wedge]
      · have := mem_region.mp hr
        rw [mem_wedge]
        omega
    have hz : (0,0) ∉ region a j x := by simp [mem_region]
    have hc := card_le_card hs
    rw [card_insert_of_notMem hz] at hc
    have hw := wedge_size (j+1)
    unfold x at hf hc
    omega

theorem wedge_window (a : ℕ → ℕ) (k j : ℕ) (x : ℕ) (hxk : x ≤ a k)
    (hj : 2*j ≤ k+1)
    (ha : StrictMono a) (step : ∀ t < j, a t + a (k-t) ≤ a k) :
    (region a (k-j) x).card + (wedge j).card ≤
    (region a k (a k)).card := by
  let V := region a (k-j) x
  let W := region a k (a k)
  have sub : V ⊆ W := by
    intro p hp
    obtain ⟨le,lo,hi,hx⟩ := mem_region.mp hp
    exact mem_region.mpr ⟨le,lo,hi.trans (Nat.sub_le _ _),
      hx.trans hxk⟩
  have hin : (wedge j).card ≤ (W \ V).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,k-p.2))
    · intro p hp
      obtain ⟨ht,hi⟩ := mem_wedge.mp hp
      apply mem_sdiff.mpr
      refine ⟨mem_region.mpr ?_, ?_⟩
      · exact ⟨by dsimp; omega, by dsimp; omega, Nat.sub_le _ _,
          (Nat.add_le_add_right (ha.monotone hi) _).trans (step _ ht)⟩
      · intro hv
        have hle := (mem_region.mp hv).2.2.1
        dsimp at hle
        omega
    · intro p hp q hq h
      have h₁ := (mem_wedge.mp hp).1
      have h₂ := (mem_wedge.mp hq).1
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
  rw [card_sdiff_of_subset sub] at hin
  have hcard := card_le_card sub
  change V.card + (wedge j).card ≤ W.card
  omega

theorem rosen_triangle {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 0)
    (hpin : ∀ k, pairCount a k (a k) = a k)
    (hcover : ∀ k x : ℕ, x < a (k+1) → x ≤ pairCount a k x)
    (k j : ℕ) (hj : 2*j ≤ k+1) :
    j*(j+1) + 2*a (k-j) ≤ 2*a k := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have step : ∀ t < j, a t + a (k-t) ≤ a k := by
      intro t ht
      have ht₁ := ih t ht (by omega)
      have ht₂ := triangle_upper h0 hcover t
      omega
    have h := wedge_window a k j (a (k-j)) (ha.monotone (Nat.sub_le _ _)) hj ha step
    change pairCount a (k-j) (a (k-j)) + (wedge j).card ≤ pairCount a k (a k) at h
    rw [hpin, hpin] at h
    have := wedge_size j
    omega

end Erdos954
end

/-! Unconditional conclusions for the sequence in the statement of Erdős 954. -/

section
open Finset
namespace Erdos954

theorem jump (k j : ℕ) (hj : 2*j ≤ k+1) :
    j*(j+1) + 2*rosen (k-j) ≤ 2*rosen k :=
  rosen_triangle rosen_strict rosen_zero rosen_pin rosen_covers k j hj

theorem triangular_ceiling (j : ℕ) : 2 * rosen j ≤ j*(j+1) :=
  triangle_upper rosen_zero rosen_covers j

theorem superadditive (m n : ℕ) : rosen m + rosen n ≤ rosen (m+n) := by
  rcases le_total m n with h|h
  · have hh := jump (m+n) m (by omega)
    rw [Nat.add_sub_cancel_left] at hh
    have := triangular_ceiling m
    omega
  · have hh := jump (m+n) n (by omega)
    rw [Nat.add_sub_cancel] at hh
    have := triangular_ceiling n
    omega

theorem inner_block (k m : ℕ) (hm : 2*m ≤ k) :
    m*(m+3) ≤ 2 * (region rosen m (rosen k)).card := by
  have hs : wedge (m+1) ⊆ insert (0,0) (region rosen m (rosen k)) := by
    intro p hp
    obtain ⟨hl,hi⟩ := mem_wedge.mp hp
    by_cases hz : p.2 = 0
    · exact mem_insert.mpr (.inl (Prod.ext (by dsimp; omega) hz))
    refine mem_insert.mpr (.inr (mem_region.mpr ⟨hi,by omega,by omega,?_⟩))
    exact (superadditive _ _).trans (rosen_strict.monotone (by omega))
  have hz : (0,0) ∉ region rosen m (rosen k) := by simp [mem_region]
  have hc := card_le_card hs
  rw [card_insert_of_notMem hz] at hc
  nlinarith only [hc,wedge_size (m+1)]

theorem quadratic_floor (k : ℕ) : k^2 + 4*k ≤ 4 * rosen k + 1 := by
  let m := k / 2
  let j := k - m
  have hm : 2*m ≤ k := by unfold m; omega
  have hj : 2*j ≤ k+1 := by unfold j m; omega
  have hmk : k-j = m := by unfold j m; omega
  have hx : ∀ t < j, rosen t + rosen (k-t) ≤ rosen k := by
    intro t ht
    exact (superadditive _ _).trans (rosen_strict.monotone (by omega))
  have hw := wedge_window rosen k j (rosen k) le_rfl hj rosen_strict hx
  rw [hmk] at hw
  have hcount : (region rosen k (rosen k)).card = rosen k := rosen_pin k
  rw [hcount] at hw
  have hb := inner_block k m hm
  have hs := wedge_size j
  have he : k = m+j := by unfold j; omega
  have hh : k^2 + 4*k ≤ 2*(m*(m+3)+j*(j+1))+1 := by
    rw [he]
    nlinarith only [sq_nonneg ((m:ℤ)+1-j)]
  omega

end Erdos954
end

/-!
The exact bound is stated by cross multiplication in ℕ.
-/
open Finset
namespace Erdos954.Max

def ExactMaximum : Prop :=
  ∀ n : ℕ, n ≤ solutionCount n ∧ 6 * solutionCount n ≤ 7 * n ∧
    (6 * solutionCount n = 7 * n ↔ n = 0 ∨ n = 6)

noncomputable def pairs (n : ℕ) := region rosen n n

theorem mem_pairs {n : ℕ} {a : ℕ × ℕ} :
    a ∈ pairs n ↔ a.1 ≤ a.2 ∧ 0 < a.2 ∧ rosen a.1 + rosen a.2 ≤ n := by
  rw [pairs, mem_region]
  have hle : a.2 ≤ rosen a.2 := rosen_strict.id_le _
  omega

theorem card_pairs (n : ℕ) : (pairs n).card = solutionCount n := rfl

theorem covers (n : ℕ) : n ≤ solutionCount n :=
  rosen_covers n n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (rosen_strict.id_le _))

theorem truncate (n k : ℕ) (hk : n < rosen (k+1)) :
    solutionCount n = pairCount rosen k n := by
  change (pairs n).card = (region rosen k n).card
  apply congrArg Finset.card
  ext a
  rw [mem_pairs, mem_region]
  have : rosen a.2 ≤ n → a.2 ≤ k := by
    intro h
    exact Nat.le_of_lt_succ (rosen_strict.lt_iff_lt.mp (h.trans_lt hk))
  omega

theorem pin (k : ℕ) : solutionCount (rosen k) = rosen k := by
  rw [truncate _ k (rosen_strict (Nat.lt_succ_self _)), rosen_pin]

theorem pairs_mono {x y : ℕ} (h : x ≤ y) : pairs x ⊆ pairs y := by
  intro p hp
  rw [mem_pairs] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.trans h⟩

theorem window (k x : ℕ) (hx : x ≤ rosen k) :
    (pairs (rosen k) \ pairs x).card ≤ rosen k - x := by
  rw [card_sdiff_of_subset (pairs_mono hx), card_pairs, card_pairs, pin]
  exact Nat.sub_le_sub_left (covers x) _

/-- At most d+1 pairs in the full terminal window, including repeated sums. -/
theorem defects (k d : ℕ) :
    ((pairs (rosen k)).filter (fun a =>
      rosen k - (rosen a.1 + rosen a.2) ≤ d)).card ≤ d + 1 := by
  by_cases h : rosen k ≤ d+1
  · exact (card_filter_le _ _).trans (by rw [card_pairs, pin]; exact h)
  let x := rosen k - (d+1)
  have he : x ≤ rosen k := Nat.sub_le _ _
  have sub : ((pairs (rosen k)).filter (fun a =>
      rosen k - (rosen a.1 + rosen a.2) ≤ d)) ⊆ pairs (rosen k) \ pairs x := by
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    refine mem_sdiff.mpr ⟨ha, ?_⟩
    intro hax
    have := (mem_pairs.mp hax).2.2
    unfold x at this
    omega
  apply (card_le_card sub).trans
  apply (window k x he).trans
  unfold x
  omega

theorem count_congr {f g : ℕ → ℕ} {k : ℕ}
    (h : ∀ i ≤ k, f i = g i) (x : ℕ) :
    pairCount f k x = pairCount g k x := by
  unfold pairCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  simp only [mem_product, mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

def Valid (f : ℕ → ℕ) (k : ℕ) : Prop :=
  f 0 = 0 ∧ ∀ j < k, pairCount f j (f (j+1)) < f (j+1) ∧
    ∀ x < f (j+1), x ≤ pairCount f j x

instance (f : ℕ → ℕ) (k : ℕ) : Decidable (Valid f k) := by
  unfold Valid
  infer_instance

/-- A finite certificate computes the *genuine* greedy prefix. -/
theorem agree {f : ℕ → ℕ} {k : ℕ} (h : Valid f k) :
    ∀ i ≤ k, f i = rosen i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact h.1.trans rosen_zero.symm
    | succ j =>
      have old : ∀ i ≤ j, f i = rosen i := fun i h' => ih i (by omega) (by omega)
      have fd := h.2 j hi
      have fr := first_deficit j
      rcases lt_trichotomy (f (j+1)) (rosen (j+1)) with ht|ht|ht
      · have hx := fr.2 _ ht
        rw [← count_congr old] at hx
        omega
      · exact ht
      · have hx := fd.2 _ ht
        rw [count_congr old] at hx
        omega

def finiteClaim (f : ℕ → ℕ) (k n : ℕ) : Prop :=
  6 * pairCount f k n ≤ 7*n ∧ (6 * pairCount f k n = 7*n ↔ n = 0 ∨ n = 6)

instance (f : ℕ → ℕ) (k n : ℕ) : Decidable (finiteClaim f k n) := by
  unfold finiteClaim
  infer_instance

theorem transfer {f : ℕ → ℕ} {k n : ℕ}
    (h : Valid f (k+1)) (hk : n < f (k+1)) (hc : finiteClaim f k n) :
    6 * solutionCount n ≤ 7*n ∧ (6 * solutionCount n = 7*n ↔ n = 0 ∨ n = 6) := by
  have ha := agree h
  rw [ha (k+1) le_rfl] at hk
  rw [truncate n k hk, ← count_congr (f:=f) (fun i (hi : i ≤ k) => ha i (by omega))]
  exact hc

end Erdos954.Max

/-! A finite bound for pairs above the antidiagonal with bounded variation
of the sum among pairs sharing an index. -/

section

namespace Erdos954

open Finset

/-- An incidence records an index and the sum of its pair. The sums in row
i lie between k + 1 and k + i and are within d of the smallest sum. -/
private theorem incidence_row {k d : ℕ} (S : Finset (ℕ × ℕ))
    (bounds : ∀ p ∈ S, k < p.2 ∧ p.2 ≤ k + p.1)
    (spread : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 ≤ q.2 + d) (i : ℕ) :
    (S.filter fun p => p.1 = i).card ≤ min i (d + 1) := by
  let R := S.filter fun p => p.1 = i
  change R.card ≤ min i (d + 1)
  rcases R.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨q, hq, low⟩ := exists_min_image R Prod.snd h
  obtain ⟨hqs, hqi⟩ := mem_filter.mp hq
  rw [← card_range (min i (d + 1))]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - q.2)
  · intro p hp
    have hl := low p hp
    obtain ⟨hps, hpi⟩ := mem_filter.mp hp
    have := spread p hps q hqs (hpi.trans hqi.symm)
    have := bounds p hps
    have := bounds q hqs
    change p.2 - q.2 ∈ range _
    exact mem_range.mpr (by omega)
  · intro p hp t ht he
    have := low p hp
    have := low t ht
    change p.2 - q.2 = t.2 - q.2 at he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm) (by omega)

private theorem incidence_total {k d : ℕ} (S : Finset (ℕ × ℕ)) (hk : d ≤ k)
    (top : ∀ p ∈ S, p.1 ≤ k)
    (row : ∀ i, (S.filter fun p => p.1 = i).card ≤ min i (d + 1)) :
    2 * S.card + d * (d + 1) ≤ 2 * k * (d + 1) := by
  let f (n : ℕ) := (S.filter fun p => p.1 ≤ n).card
  have zero : f 0 = 0 := by
    simpa [f] using row 0
  have step (n : ℕ) : f (n + 1) ≤ f n + min (n + 1) (d + 1) := by
    have hs : (S.filter fun p => p.1 ≤ n + 1) ⊆
        (S.filter fun p => p.1 ≤ n) ∪ (S.filter fun p => p.1 = n + 1) := by
      intro p hp
      obtain ⟨hp, hi⟩ := mem_filter.mp hp
      rcases lt_or_eq_of_le hi with hl | he
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, Nat.le_of_lt_succ hl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, he⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (row _) _))
  have triangle (n : ℕ) : 2 * f n ≤ n * (n + 1) := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      have inc : f (n + 1) ≤ f n + (n + 1) := by have := step n; omega
      linarith
  have tail (m : ℕ) (hm : d ≤ m) : 2 * f m + d * (d + 1) ≤ 2 * m * (d + 1) := by
    induction m, hm using Nat.le_induction with
    | base => linarith only [triangle d]
    | succ m _ ih =>
      have inc : f (m + 1) ≤ f m + (d + 1) := by have := step m; omega
      linarith only [inc, ih]
  have finish : f k = S.card := card_filter_eq_iff.mpr top
  rw [← finish]
  exact tail k hk

/-- Symmetrize each pair by recording its sum once at each distinct index.
The only repetitions are diagonal pairs, whose indices exceed k/2. -/
theorem row_bound {k d : ℕ} (A : Finset (ℕ × ℕ)) (hk : d ≤ k)
    (h : ∀ p ∈ A, p.1 ≤ p.2 ∧ p.2 ≤ k ∧ k < p.1 + p.2)
    (width : ∀ p ∈ A, ∀ q ∈ A,
      (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) →
      p.1 + p.2 ≤ q.1 + q.2 + d) :
    4 * A.card + d ^ 2 + d ≤ 2 * k * d + 3 * k + 1 := by
  let left (p : ℕ × ℕ) := (p.1, p.1 + p.2)
  let right (p : ℕ × ℕ) := (p.2, p.1 + p.2)
  let S := A.image left ∪ A.image right
  have lift {p} (hp : p ∈ S) :
      ∃ a ∈ A, (p.1 = a.1 ∨ p.1 = a.2) ∧ p.2 = a.1 + a.2 := by
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      exact ⟨a, ha, Or.inl rfl, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      exact ⟨a, ha, Or.inr rfl, rfl⟩
  have top : ∀ p ∈ S, p.1 ≤ k := by
    intro p hp
    obtain ⟨a, ha, hor, _⟩ := lift hp
    have := h a ha
    omega
  have bounds : ∀ p ∈ S, k < p.2 ∧ p.2 ≤ k + p.1 := by
    intro p hp
    obtain ⟨a, ha, hor, he⟩ := lift hp
    have := h a ha
    omega
  have spread : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 ≤ q.2 + d := by
    intro p hp q hq he
    obtain ⟨a, ha, ha', ea⟩ := lift hp
    obtain ⟨b, hb, hb', eb⟩ := lift hq
    rw [ea, eb]
    exact width a ha b hb (by omega)
  have total := incidence_total S hk top (incidence_row S bounds spread)
  have hl : (A.image left).card = A.card := by
    apply card_image_of_injOn
    intro p _ q _ he
    simp only [left, Prod.mk.injEq] at he
    exact Prod.ext he.1 (by omega)
  have hr : (A.image right).card = A.card := by
    apply card_image_of_injOn
    intro p _ q _ he
    simp only [right, Prod.mk.injEq] at he
    exact Prod.ext (by omega) he.1
  have diag : ∀ p ∈ A.image left ∩ A.image right,
      k < 2 * p.1 ∧ p.1 ≤ k ∧ p.2 = 2 * p.1 := by
    intro p hp
    obtain ⟨hlp, hrp⟩ := mem_inter.mp hp
    obtain ⟨a, ha, ea⟩ := mem_image.mp hlp
    obtain ⟨b, hb, eb⟩ := mem_image.mp hrp
    have := h a ha
    have := h b hb
    have e₁ := congrArg Prod.fst ea
    have e₂ := congrArg Prod.fst eb
    have e₃ := congrArg Prod.snd ea
    have e₄ := congrArg Prod.snd eb
    simp only [left, right] at e₁ e₂ e₃ e₄
    omega
  have cap : (A.image left ∩ A.image right).card ≤ (k+1)/2 := by
    rw [← card_range ((k+1)/2)]
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => k - p.1)
    · intro p hp
      have := diag p hp
      change k - p.1 ∈ range ((k+1)/2)
      exact mem_range.mpr (by omega)
    · intro p hp q hq he
      have := diag p hp
      have := diag q hq
      change k - p.1 = k - q.1 at he
      exact Prod.ext (by omega) (by omega)
  have count : S.card + (A.image left ∩ A.image right).card = A.card + A.card := by
    exact (card_union_add_card_inter _ _).trans (congrArg₂ Nat.add hl hr)
  have : 2 * (A.image left ∩ A.image right).card ≤ k + 1 := by omega
  linarith

end Erdos954

end

/-! A bound for the new pairs between a reset and the next reset. -/
section
open Finset
namespace Erdos954

theorem last_index (n : ℕ) :
    ∃ k ≤ n, rosen k ≤ n ∧ ∀ i, rosen i ≤ n → i ≤ k := by
  let A := (range (n+1)).filter (fun j => rosen j ≤ n)
  have ex : A.Nonempty := ⟨0, by simp [A, rosen_zero]⟩
  have ha := mem_filter.mp (A.max'_mem ex)
  refine ⟨_,Nat.le_of_lt_succ (mem_range.mp ha.1),ha.2,?_⟩
  intro i hi
  have hin : i ≤ n := (rosen_strict.id_le i).trans hi
  exact A.le_max' i (mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩)

theorem shift_distance (u i j s : ℕ)
    (hi : rosen u + rosen i ≤ s + (rosen u + rosen j)) :
    rosen (i-j) ≤ s := by
  by_cases le : j ≤ i
  · have h := superadditive (i-j) j
    rw [Nat.sub_add_cancel le] at h
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega), rosen_zero]
    omega

theorem adjacent_width {n k t : ℕ} (ht : ∀ i, rosen i ≤ n - rosen k - 1 → i ≤ t)
    {p q : ℕ × ℕ} (hp : rosen p.1 + rosen p.2 ≤ n) (hq : rosen k < rosen q.1 + rosen q.2)
    (share : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) :
    p.1 + p.2 ≤ q.1 + q.2 + t := by
  rcases share with h|h|h|h
  · rw [h] at hp ⊢
    have := ht _ (shift_distance q.1 p.2 q.2 _ (by omega))
    omega
  · rw [h] at hp ⊢
    have := ht _ (shift_distance q.2 p.2 q.1 _ (by omega))
    omega
  · rw [h] at hp ⊢
    have := ht _ (shift_distance q.1 p.1 q.2 _ (by omega))
    omega
  · rw [h] at hp ⊢
    have := ht _ (shift_distance q.2 p.1 q.1 _ (by omega))
    omega

/-- Adaptation of Lopez. Keep the witness of maximality for k. -/
theorem new_pairs_with_top (n : ℕ) (large : n < solutionCount n) :
    ∃ k d : ℕ, ∃ A : Finset (ℕ × ℕ),
      d ≤ k ∧ (∀ i, rosen i ≤ n → i ≤ k) ∧ rosen k ≤ n ∧ rosen d < n - rosen k ∧
      solutionCount n = rosen k + A.card ∧
      (∀ p ∈ A, p.1 ≤ p.2 ∧ p.2 ≤ k ∧ k < p.1 + p.2) ∧
      (∀ p ∈ A, ∀ q ∈ A, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) →
        p.1 + p.2 ≤ q.1 + q.2 + d) := by
  obtain ⟨k,hkn,hk,top⟩ := last_index n
  have hy : rosen k < n := by
    by_contra! h
    have hsub : region rosen n n ⊆ region rosen k (rosen k) := by
      intro p hp
      obtain ⟨h1,h2,_,h4⟩ := mem_region.mp hp
      exact mem_region.mpr ⟨h1,h2,top _ (by omega),h4.trans h⟩
    have h1 : (region rosen k (rosen k)).card = rosen k := rosen_pin k
    have h2 : (region rosen n n).card = solutionCount n := rfl
    have := card_le_card hsub
    omega
  obtain ⟨d,_,hd,ht⟩ := last_index (n-rosen k-1)
  let B := region rosen n n
  let C := region rosen k (rosen k)
  have sub : C ⊆ B := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := mem_region.mp hp
    exact mem_region.mpr ⟨h1,h2,h3.trans hkn,h4.trans hk⟩
  have data : ∀ p ∈ B \ C, p.1 ≤ p.2 ∧ p.2 ≤ k ∧
      rosen k < rosen p.1 + rosen p.2 ∧ rosen p.1 + rosen p.2 ≤ n := by
    intro p hp
    obtain ⟨hb,hc⟩ := mem_sdiff.mp hp
    obtain ⟨h1,h2,_,h4⟩ := mem_region.mp hb
    have h3 := top p.2 (by omega)
    exact ⟨h1,h3,lt_of_not_ge (fun h => hc (mem_region.mpr ⟨h1,h2,h3,h⟩)),h4⟩
  refine ⟨k,d,B \ C,top d (by omega),top,hk,by omega,?_,?_,?_⟩
  · have h0 : solutionCount n = B.card := rfl
    have h1 : C.card = rosen k := rosen_pin k
    have h2 := card_le_card sub
    rw [card_sdiff_of_subset sub]
    omega
  · intro p hp
    obtain ⟨le,hi,lo,_⟩ := data p hp
    exact ⟨le,hi,lt_of_not_ge (fun h => (not_le_of_gt lo)
      ((superadditive _ _).trans (rosen_strict.monotone h)))⟩
  · intro p hp q hq h
    exact adjacent_width ht (data p hp).2.2.2 (data q hq).2.2.1 h

end Erdos954
end
