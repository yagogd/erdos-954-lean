module

public import Erdos954.Sequence

@[expose] public section

set_option autoImplicit false

/-! Weighted pair counts, local increments and the half-height identity.
The count F includes zero. A contact is a value y = rosen k, where R(y) = y. -/

namespace Erdos954.Max
open Finset
noncomputable section
set_option maxHeartbeats 600000

/-- First difference of twice the square root, used for Abel summation. -/
def phi (d : ℕ) : ℝ := 2 * (Real.sqrt ((d : ℝ)+1) - Real.sqrt d)

theorem rationalize (d : ℕ) :
    phi d = 2 / (Real.sqrt ((d : ℝ)+1) + Real.sqrt d) := by
  rw [eq_div_iff (by positivity : Real.sqrt ((d : ℝ)+1) + Real.sqrt d ≠ 0)]
  unfold phi
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) + 1), Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)]

theorem phi_antitone : Antitone phi := by
  intro i j ij
  rw [rationalize, rationalize]
  have h : (i : ℝ) ≤ j := Nat.cast_le.mpr ij
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt h))

def defect (y : ℕ) (p : ℕ × ℕ) := y - (rosen p.1 + rosen p.2)

theorem abel_pairs (k : ℕ) (P : Finset (ℕ × ℕ)) (sub : P ⊆ pairs (rosen k)) :
    ∑ p ∈ P, phi (defect (rosen k) p) ≤ 2 * Real.sqrt P.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨p,hp,hm⟩ := P.exists_max_image (defect (rosen k)) h
    have hc : P.card ≤ defect (rosen k) p + 1 := by
      apply le_trans _ (defects k (defect (rosen k) p))
      exact card_le_card (fun a ha => mem_filter.mpr ⟨sub ha, hm a ha⟩)
    have small := ih (P.erase p) (erase_ssubset hp) ((erase_subset p P).trans sub)
    have step : (P.erase p).card + 1 = P.card := card_erase_add_one hp
    have lt : (P.erase p).card ≤ defect (rosen k) p := by omega
    have rwc : ((P.card : ℕ) : ℝ) = ((P.erase p).card : ℝ)+1 := by
      exact_mod_cast step.symm
    rw [← sum_erase_add _ _ hp, rwc]
    have key := phi_antitone lt
    unfold phi at key small ⊢
    linarith only [key, small]

def indices (n : ℕ) : Finset ℕ := (range (n+1)).filter (fun i => rosen i ≤ n)
def F (n : ℕ) : ℕ := (indices n).card
def potential (n : ℕ) : ℝ := ∑ i ∈ indices n, phi (n - rosen i)
@[simp] theorem mem_indices {n i : ℕ} : i ∈ indices n ↔ rosen i ≤ n := by
  have hh : i ≤ rosen i := rosen_strict.id_le i
  simp only [indices, mem_filter, mem_range]
  omega

theorem indices_mono : Monotone indices := by
  intro n m h i hi
  exact mem_indices.mpr ((mem_indices.mp hi).trans h)

def row (y j : ℕ) : Finset (ℕ × ℕ) := indices (y - rosen j) ×ˢ ({j} : Finset ℕ)

theorem rows_disjoint (y : ℕ) (E : Finset ℕ) :
    (↑E : Set ℕ).PairwiseDisjoint (row y) := by
  intro a _ b _ hab
  refine disjoint_left.mpr ?_
  intro p h₁ h₂
  exact hab ((mem_singleton.mp (mem_product.mp h₁).2).symm.trans
    (mem_singleton.mp (mem_product.mp h₂).2))

def Terminal (y : ℕ) (E : Finset ℕ) : Prop :=
  ∀ i ∈ E, y < 2 * rosen i ∧ rosen i ≤ y

theorem rows_subset {y : ℕ} {E : Finset ℕ} (ht : Terminal y E) :
    E.biUnion (row y) ⊆ pairs y := by
  rintro ⟨i,j⟩ h
  obtain ⟨a,ha,hr⟩ := mem_biUnion.mp h
  simp only [row, mem_product, mem_indices, mem_singleton] at hr
  obtain ⟨hi,rfl⟩ := hr
  obtain ⟨h₁,h₂⟩ := ht j ha
  have hpos : 0 < j := by
    by_contra! h
    have hj : j = 0 := by omega
    rw [hj, rosen_zero] at h₁
    omega
  exact mem_pairs.mpr ⟨rosen_strict.le_iff_le.mp (by dsimp; omega), hpos, by dsimp; omega⟩

def cost (y : ℕ) (E : Finset ℕ) : ℕ := ∑ j ∈ E, F (y - rosen j)

theorem card_rows (y : ℕ) (E : Finset ℕ) :
    (E.biUnion (row y)).card = cost y E := by
  rw [card_biUnion (rows_disjoint y E)]
  simp [row, cost, F]

theorem abel_rows (k : ℕ) (E : Finset ℕ) (ht : Terminal (rosen k) E) :
    ∑ j ∈ E, potential (rosen k - rosen j) ≤ 2 * Real.sqrt (cost (rosen k) E) := by
  have h := abel_pairs k _ (rows_subset ht)
  rw [card_rows, sum_biUnion (rows_disjoint _ E)] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j hj
  rw [row, sum_product]
  simp only [sum_singleton, potential, defect, Nat.sub_sub]
  simp [Nat.add_comm]

end
end Erdos954.Max

namespace Erdos954.Max
open Finset
noncomputable section
set_option maxHeartbeats 800000

/-- Last contact, including the case n = 0. -/
theorem last (n : ℕ) : ∃ k, rosen k ≤ n ∧ indices n = range (k+1) ∧ indices n = indices (rosen k) := by
  have hn : (indices n).Nonempty := ⟨0, mem_indices.mpr (by rw [rosen_zero]; omega)⟩
  let k := (indices n).max' hn
  have hk : rosen k ≤ n := mem_indices.mp (max'_mem _ hn)
  have he : ∀ i, i ∈ indices n ↔ i ≤ k := by
    intro i
    exact ⟨fun h => le_max' _ _ h, fun h => mem_indices.mpr ((rosen_strict.monotone h).trans hk)⟩
  refine ⟨k,hk,?_,?_⟩
  · ext i
    rw [he, mem_range, Nat.lt_succ_iff]
  · ext i
    rw [he, mem_indices, rosen_strict.le_iff_le]

theorem initial_segment (n : ℕ) : indices n = range (F n) := by
  obtain ⟨k,_,he,_⟩ := last n
  simp only [F, he, card_range]

theorem rank_iff {n i : ℕ} : i < F n ↔ rosen i ≤ n := by
  rw [← mem_range, ← initial_segment, mem_indices]

theorem count_at_contact (k : ℕ) : F (rosen k) = k+1 := by
  have eq : indices (rosen k) = range (k+1) := by
    ext i
    rw [mem_indices, rosen_strict.le_iff_le, mem_range, Nat.lt_succ_iff]
  rw [F,eq,card_range]

def recent (n : ℕ) := indices n \ indices (n/2)

theorem mem_recent {n j : ℕ} : j ∈ recent n ↔ n < 2*rosen j ∧ rosen j ≤ n := by
  simp only [recent, mem_sdiff, mem_indices]
  omega

theorem terminal_recent (n : ℕ) : Terminal n (recent n) := fun _ h => mem_recent.mp h

theorem card_recent (n : ℕ) : (recent n).card + F (n/2) = F n :=
  card_sdiff_add_card_eq_card (indices_mono (Nat.div_le_self _ _))

theorem mem_rows_recent {n i j : ℕ} :
    (i,j) ∈ (recent n).biUnion (row n) ↔
      n < 2*rosen j ∧ rosen i + rosen j ≤ n := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨a,ha,hr⟩
    simp only [row, mem_product, mem_indices, mem_singleton] at hr
    obtain ⟨hi,rfl⟩ := hr
    have := mem_recent.mp ha
    omega
  · intro h
    refine ⟨j,mem_recent.mpr (by omega),?_⟩
    simp only [row, mem_product, mem_indices, mem_singleton]
    exact ⟨by omega, trivial⟩

/-- The diagonal is included. Only the artificial origin is inserted. -/
theorem half_split (n : ℕ) :
    2 * (solutionCount n + 1) = F (n/2)*(F (n/2)+1) + 2 * cost n (recent n) := by
  have split : insert (0,0) (pairs n) = wedge (F (n/2)) ∪ (recent n).biUnion (row n) := by
    ext ⟨i,j⟩
    rw [mem_insert, mem_pairs, mem_union, mem_wedge, mem_rows_recent]
    change (i,j) = (0,0) ∨ i ≤ j ∧ 0 < j ∧ rosen i + rosen j ≤ n ↔
      j < F (n/2) ∧ i ≤ j ∨ n < 2 * rosen j ∧ rosen i + rosen j ≤ n
    rw [Prod.mk.injEq, rank_iff]
    have hi : i ≤ j ↔ rosen i ≤ rosen j := rosen_strict.le_iff_le.symm
    have zero : j = 0 → rosen j = 0 := fun h => h ▸ rosen_zero
    omega
  have dis : Disjoint (wedge (F (n/2))) ((recent n).biUnion (row n)) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    have h : rosen j ≤ n/2 := rank_iff.mp (mem_wedge.mp hi).1
    have := (mem_rows_recent.mp hj).1
    omega
  have orig : (0,0) ∉ pairs n := by simp [mem_pairs]
  have h := congrArg Finset.card split
  rw [card_insert_of_notMem orig,card_pairs,card_union_of_disjoint dis,card_rows] at h
  rw [h, Nat.mul_add, wedge_size]

/-- Every solution is in the index triangle of side F n. -/
theorem full_triangle (n : ℕ) : 2 * (solutionCount n+1) ≤ F n * (F n + 1) := by
  have h : insert (0,0) (pairs n) ⊆ wedge (F n) := by
    intro a ha
    rw [mem_wedge,rank_iff]
    rcases mem_insert.mp ha with h|h
    · subst a
      simp [rosen_zero]
    · have h' := mem_pairs.mp h
      omega
  have ho : (0,0) ∉ pairs n := by simp [mem_pairs]
  have hl := card_le_card h
  rw [card_insert_of_notMem ho, card_pairs] at hl
  rw [← wedge_size]
  exact Nat.mul_le_mul_left 2 hl

end
end Erdos954.Max

namespace Erdos954.Max
open Finset
set_option maxHeartbeats 600000

def LastAt (n k : ℕ) := rosen k ≤ n ∧ n < rosen (k+1)

theorem last_exists (n : ℕ) : ∃ k, LastAt n k := by
  obtain ⟨k,_,a,b⟩ := last_index n
  exact ⟨k,a,lt_of_not_ge (fun h => (Nat.not_succ_le_self k) (b (k+1) h))⟩

theorem last_count {n k : ℕ} (h : LastAt n k) : F n = k+1 := by
  have a : k < F n := rank_iff.mpr h.1
  have b : ¬ k+1 < F n := fun z => (not_le_of_gt h.2) (rank_iff.mp z)
  omega

theorem near_arithmetic (k d u y z : ℕ)
    (hk : k^2 + 4*k ≤ 4*y+1)
    (hd : d^2 + 4*d + 3 ≤ 4*z)
    (hc : 4*u + d^2 + d ≤ 2*k*d + 3*k + 1) :
    48*u + 127 + 156*d ≤ 4*y + 528*z := by
  nlinarith only [hk,hd,hc,sq_nonneg ((k:ℤ)+2-6*(2*d+3))]

/-- Keep the additive saving for use at the end of the finite prefix. -/
theorem near_estimate {n k : ℕ} (h : LastAt n k) (hh : n < solutionCount n) :
    48 * solutionCount n + 127 ≤ 52 * rosen k + 528 * (n - rosen k) := by
  obtain ⟨l,d,A,hd,top,hl,hs,eq,hi,hw⟩ := new_pairs_with_top n hh
  have hkl := top k h.1
  have hlk : l < k+1 := rosen_strict.lt_iff_lt.mp (hl.trans_lt h.2)
  have hle : l = k := by omega
  subst l
  have hdf := quadratic_floor d
  have f := near_arithmetic k d A.card (rosen k) (n-rosen k)
    (quadratic_floor k) (by omega) (row_bound A hd hi hw)
  rw [eq]
  omega

/-- All n at distance at most one 118th of their last contact, at any scale. -/
theorem near_unconditional {n k : ℕ} (hn : 0 < n) (h : LastAt n k)
    (hy : 118*(n-rosen k) ≤ rosen k) : 6 * solutionCount n < 7*n := by
  by_cases hh : n < solutionCount n
  · have := near_estimate h hh
    have := h.1
    omega
  · omega

theorem separated_near {n k : ℕ} (hn : 0 < n) (h : LastAt n k)
    (hy : 118*(n-rosen k) ≤ rosen k) (hc : n ≤ 1012028 ∨ n-rosen k ≤ 1) :
    200000 * solutionCount n < 233333*n := by
  by_cases hh : n < solutionCount n
  · have := near_estimate h hh
    have := h.1
    omega
  · omega

end Erdos954.Max

namespace Erdos954.Max
open Finset
noncomputable section
theorem same_indices {n k : ℕ} (h : LastAt n k) : indices n = indices (rosen k) := by
  rw [initial_segment n,initial_segment (rosen k),last_count h,count_at_contact]

theorem recent_subset {n k : ℕ} (h : LastAt n k) : recent n ⊆ recent (rosen k) := by
  intro i hi
  have hi' := mem_recent.mp hi
  have hx : rosen i ≤ rosen k := mem_indices.mp (by rw [← same_indices h]; exact mem_indices.mpr hi'.2)
  exact mem_recent.mpr ⟨lt_of_le_of_lt h.1 hi'.1,hx⟩

end
end Erdos954.Max

namespace Erdos954.Max
theorem before_next {n k : ℕ} (h : LastAt n k) :
    solutionCount n ≤ rosen (k+1) - 1 := by
  have monotone : pairCount rosen k n ≤ pairCount rosen k (rosen (k+1)) := by
    apply Finset.card_le_card
    intro p hp
    change p ∈ region rosen k n at hp
    change p ∈ region rosen k (rosen (k+1))
    rw [mem_region] at hp ⊢
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans h.2.le⟩
  rw [truncate n k h.2]
  have deficit := (first_deficit k).1
  omega

/-- All sufficiently short complete gaps, without finite data or potential assumptions. -/
theorem short_gap {n k : ℕ} (hn : 0 < n) (h : LastAt n k)
    (gap : 708 * (rosen (k+1)-1) ≤ 833 * rosen k) :
    6 * solutionCount n < 7*n := by
  by_cases near : 118*(n-rosen k) ≤ rosen k
  · exact near_unconditional hn h near
  have h1 := before_next h
  have h2 := h.1
  omega

end Erdos954.Max

namespace Erdos954.Max
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- Deficit of the weighted estimate. Its total is paid for by the
contribution at offset zero, where the potential is exactly 2. -/
def debt (n : ℕ) : ℝ := max 0 (1 - 1188/2000 * potential n)
def Paid (n : ℕ) := ∑ d ∈ range n, debt d ≤ 188/1000

theorem paid_down {x y : ℕ} (h : Paid y) (le : x ≤ y) : Paid x :=
  (sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => le_max_left (0:ℝ) _)).trans h

theorem at_origin : indices 0 = {0} := by
  ext i
  have h : i ≤ rosen i := rosen_strict.id_le i
  rw [mem_indices,mem_singleton]
  constructor
  · intro hn; omega
  · intro hi; rw [hi,rosen_zero]

theorem origin_credit : potential 0 = 2 := by
  simp [potential,at_origin,phi]

theorem count_cauchy {p u y : ℝ} (_hp : 0 ≤ p) (_hu : 0 ≤ u) (hy : 0 ≤ y)
    (h : p^2 + 2*u^2 ≤ 2*y) :
    p + 1188/1000 * u ≤ 1846983/1000000 * Real.sqrt y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hy]
  nlinarith only [h, sq_nonneg (1188*p-2000*u),hy]

theorem contact_credit (k : ℕ) (E : Finset ℕ) (ht : Terminal (rosen k) E)
    (hk : k ∈ E) (budget : Paid (rosen k)) :
    (E.card : ℝ) ≤ 1188/1000 * Real.sqrt (cost (rosen k) E) := by
  let d := fun j => rosen k - rosen j
  have inj : Set.InjOn d (↑E : Set ℕ) := by
    intro i hi j hj h
    have ai := ht i hi
    have aj := ht j hj
    unfold d at h
    exact rosen_strict.injective (by omega)
  have incl : E.image d ⊆ range (rosen k) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have aa := ht j hj
    rw [mem_range]
    unfold d
    omega
  have small : ∑ j ∈ E.erase k, debt (d j) ≤ 188/1000 := by
    have hh : ∑ j ∈ E, debt (d j) ≤ 188/1000 := by
      rw [← sum_image inj]
      exact (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => le_max_left _ _)).trans budget
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => le_max_left _ _)).trans hh
  let loss := fun j => 1 - 1188/2000 * potential (d j)
  have h : ∑ j ∈ E.erase k, loss j ≤ 188/1000 :=
    (sum_le_sum (fun j (_ : j ∈ E.erase k) => le_max_right (0:ℝ) (loss j))).trans small
  have hz : loss k = -(188/1000:ℝ) := by
    simp only [loss,d,Nat.sub_self,origin_credit]
    norm_num
  have all : ∑ j ∈ E, loss j ≤ 0 := by
    rw [← sum_erase_add _ _ hk,hz]
    linarith
  unfold loss at all
  rw [sum_sub_distrib, ← mul_sum] at all
  simp only [sum_const, nsmul_eq_mul, mul_one, d] at all
  linarith only [all, abel_rows k E ht]

/-- Every subset, even one omitting the contact, gets the zero-error bound.
Replace a single selected index by the contact to decrease cost at fixed size. -/
theorem subset_exact (k : ℕ) (E : Finset ℕ) (ht : Terminal (rosen k) E)
    (budget : Paid (rosen k)) :
    (E.card : ℝ) ≤ 1188/1000 * Real.sqrt (cost (rosen k) E) := by
  by_cases hk : k ∈ E
  · exact contact_credit k E ht hk budget
  rcases E.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; positivity
  obtain ⟨j,hj⟩ := h
  have hy : 0 < rosen k := by have := ht j hj; omega
  let S := insert k (E.erase j)
  have sn : k ∉ E.erase j := fun h' => hk (mem_erase.mp h').2
  have ht' : Terminal (rosen k) S := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hh
    · omega
    · exact ht i (mem_erase.mp hh).2
  have card : S.card = E.card := by
    rw [show S = insert k (E.erase j) from rfl,card_insert_of_notMem sn,card_erase_add_one hj]
  have hc : cost (rosen k) S ≤ cost (rosen k) E := by
    unfold cost S
    rw [sum_insert sn,← sum_erase_add E (fun i => F (rosen k - rosen i)) hj,add_comm]
    exact Nat.add_le_add_left (card_le_card (indices_mono (by omega))) _
  have bound := contact_credit k S ht' (mem_insert_self _ _) budget
  rw [card] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hc)) (by norm_num))

/-- The extra +1 and the shift inside the square root can both be dropped.
For n ≥ 2 the exceptional last contact 1 is handled directly. -/
theorem upper_sharp (n : ℕ) (h : 2 ≤ n) (hb : Paid n) :
    (F n : ℝ) ≤ 1846983/1000000 * Real.sqrt n := by
  obtain ⟨k,hk,_,eq⟩ := last n
  let y := rosen k
  have hn : y ≤ n := hk
  have he : F n = F y := congrArg Finset.card eq
  have one : rosen 1 = 1 := by simp [rosen,rosenAux]
  by_cases small : y < 2
  · have kl : k ≤ 1 := rosen_strict.le_iff_le.mp (by rw [one]; exact Nat.le_of_lt_succ small)
    have f : F n ≤ 2 := by rw [he,count_at_contact];omega
    have s : (7:ℝ)/5 ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by have q : (2:ℝ) ≤ n := by exact_mod_cast h
                                linarith)
    have f' : (F n : ℝ) ≤ 2 := by exact_mod_cast f
    linarith
  have hm : 1 < F (y/2) := rank_iff.mpr (by rw [one];omega)
  have hd : F (y/2)^2 + 2*cost y (recent y) ≤ 2*n := by
    have g := half_split y
    have pin' : solutionCount y = y := pin k
    rw [pin'] at g
    nlinarith only [g,hn,show 2 ≤ F (y/2) by omega]
  have hh : (F (y/2) : ℝ)^2 + 2*Real.sqrt (cost y (recent y))^2 ≤ 2*(n:ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast hd
  have hc := count_cauchy (by positivity) (by positivity) (by positivity) hh
  have hx : ((recent y).card : ℝ) + F (y/2) = F n := by
    exact_mod_cast (card_recent y).trans he.symm
  have h1 := subset_exact k (recent y) (terminal_recent y) (paid_down hb hk)
  change ((recent y).card : ℝ) ≤ 1188/1000 * Real.sqrt (cost y (recent y)) at h1
  linarith only [h1,hc,hx]

theorem local_sharp (l h : ℕ) (hl : h ≤ l) (budget : Paid (l+h)) :
    (F (l+h) : ℝ) ≤ F l + 1188/1000 * Real.sqrt h := by
  obtain ⟨k, hk, _, eq⟩ := last (l+h)
  let E := indices (l+h) \ indices l
  have he : E.card + F l = F (l+h) :=
    card_sdiff_add_card_eq_card (indices_mono (Nat.le_add_right _ _))
  have em : ∀ j ∈ E, l < rosen j ∧ rosen j ≤ rosen k := by
    intro j hj
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hj
    rw [eq] at hu
    exact ⟨lt_of_not_ge (fun hh => hn (mem_indices.mpr hh)),mem_indices.mp hu⟩
  have ht : Terminal (rosen k) E := by
    intro j hj
    have := em j hj
    omega
  have hc : cost (rosen k) E ≤ h := by
    rw [← card_rows]
    by_cases cond : l ≤ rosen k
    · have sub : E.biUnion (row (rosen k)) ⊆ pairs (rosen k) \ pairs l := by
        intro a ha
        refine mem_sdiff.mpr ⟨rows_subset ht ha,?_⟩
        intro hab
        obtain ⟨j,hj,hp⟩ := mem_biUnion.mp ha
        have h1 := (em j hj).1
        have h2 : a.2 = j := mem_singleton.mp (mem_product.mp hp).2
        have h3 := (mem_pairs.mp hab).2.2
        rw [h2] at h3
        omega
      exact (card_le_card sub).trans ((window k l cond).trans (by omega))
    · have empty : E = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have := em j hj
        omega
      simp [empty]
  have h1 := subset_exact k E ht (paid_down budget hk)
  have h2 : Real.sqrt (cost (rosen k) E) ≤ Real.sqrt h := Real.sqrt_le_sqrt (Nat.cast_le.mpr hc)
  have h3 : (E.card : ℝ) + F l = F (l+h) := by exact_mod_cast he
  linarith only [h1,h2,h3]

theorem zero_loss_square (k u : ℝ) :
    k*(1188/1000*u)-u^2 ≤ (1188/1000)^2*k^2/4 := by
  nlinarith only [sq_nonneg (1188*k-2000*u)]

/-- Sum of the positive shortfalls below a fixed row length. -/
theorem hinge_exact (j : ℕ) (hb : Paid (rosen j)) (k : ℝ) (hk : 0 ≤ k) :
    (∑ i ∈ recent (rosen j), max 0 (k - (F (rosen j - rosen i) : ℝ))) ≤
      (1188/1000)^2*k^2/4 := by
  classical
  let y := rosen j
  let E := (recent y).filter (fun i => (F (y-rosen i) : ℝ) ≤ k)
  have ht : Terminal (rosen j) E := fun i h => terminal_recent y i (mem_filter.mp h).1
  have eq : (∑ i ∈ recent y, max 0 (k - (F (y - rosen i) : ℝ))) =
      ∑ i ∈ E, (k - (F (y - rosen i) : ℝ)) := by
    unfold E
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by linarith)
  change (∑ i ∈ recent y, max 0 (k - (F (y-rosen i) : ℝ))) ≤ _
  rw [eq, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum]
  have hu := subset_exact j E ht hb
  have hmul := mul_le_mul_of_nonneg_left hu hk
  let u := Real.sqrt (cost y E)
  have hx : u^2 = (cost y E : ℝ) := Real.sq_sqrt (by positivity)
  change (E.card : ℝ)*k - (cost y E:ℝ) ≤ _
  change k*E.card ≤ k*(1188/1000*u) at hmul
  linarith only [hmul,hx,zero_loss_square k u]

theorem upper_exact (n : ℕ) (h : 2 ≤ n) (hb : Paid n) :
    (F n : ℝ) ≤ 1848270/1000000 * Real.sqrt n := by
  linarith only [upper_sharp n h hb,Real.sqrt_nonneg (n:ℝ)]

theorem local_exact (l h : ℕ) (hl : h ≤ l) (budget : Paid (l+h)) :
    (F (l+h) : ℝ) ≤ F l + 119/100 * Real.sqrt h := by
  linarith only [local_sharp l h hl budget,Real.sqrt_nonneg (h:ℝ)]
end
end Erdos954.Max

/-! A window ending at a contact has a limited number of pairs.
In addition to the high rows, count the pairs inside a lower block. -/
namespace Erdos954.Max
open Finset
noncomputable section
set_option maxHeartbeats 650000

def prior (x j : ℕ) := if rosen j ≤ x then indices (x-rosen j) else ∅
def mates (x y j : ℕ) := indices (y-rosen j) \ prior x j

theorem mem_mates {x y i j : ℕ} (hj : rosen j ≤ y) :
    i ∈ mates x y j ↔ x < rosen i + rosen j ∧ rosen i + rosen j ≤ y := by
  by_cases h : rosen j ≤ x
  · simp only [mates, mem_sdiff, prior, ite_eq_left h, mem_indices]
    omega
  · simp only [mates, prior, ite_eq_right h, sdiff_empty, mem_indices]
    omega

theorem card_mates (x y j : ℕ) (h : x ≤ y) :
    (mates x y j).card = F (y-rosen j) - (if rosen j ≤ x then F (x-rosen j) else 0) := by
  have sub : prior x j ⊆ indices (y-rosen j) := by
    unfold prior
    split
    · exact indices_mono (Nat.sub_le_sub_right h _)
    · exact empty_subset _
  rw [mates,card_sdiff_of_subset sub]
  simp [prior,F,apply_ite Finset.card]

def block (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ B).filter (fun a => a.1 ≤ a.2)

theorem block_square (B : Finset ℕ) : B.card^2 ≤ 2*(block B).card := by
  have cover : B ×ˢ B ⊆ block B ∪ (block B).image Prod.swap := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    rcases le_total i j with l|l
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,l⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨(j,i),
        mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,l⟩, rfl⟩))
  have a := (card_le_card cover).trans (card_union_le _ _)
  have b : ((block B).image Prod.swap).card ≤ (block B).card := card_image_le
  rw [card_product] at a
  rw [sq]
  omega

def paid (x y j : ℕ) : Finset (ℕ × ℕ) := mates x y j ×ˢ ({j} : Finset ℕ)

theorem window_discount (k x : ℕ) (hx : x ≤ rosen k)
    (B : Finset ℕ) (smallRows : ∀ i ∈ B, x < 2*rosen i ∧ 2*rosen i ≤ rosen k) :
    2 * (∑ j ∈ recent (rosen k),
      (F (rosen k-rosen j) - (if rosen j ≤ x then F (x-rosen j) else 0))) +
      B.card^2 ≤ 2 * (rosen k-x) := by
  let y := rosen k
  let A := (recent y).biUnion (paid x y)
  have apart : (↑(recent y) : Set ℕ).PairwiseDisjoint (paid x y) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hi hj
    exact hij ((mem_singleton.mp (mem_product.mp hi).2).symm.trans
      (mem_singleton.mp (mem_product.mp hj).2))
  have ac : A.card = ∑ j ∈ recent y, (F (y-rosen j) -
      (if rosen j ≤ x then F (x-rosen j) else 0)) := by
    rw [show A = (recent y).biUnion (paid x y) from rfl,card_biUnion apart]
    apply sum_congr rfl
    intro j _
    rw [paid,card_product,card_singleton,mul_one,card_mates _ _ _ hx]
  have aa : ∀ a ∈ A, a ∈ pairs y \ pairs x ∧ y < 2*rosen a.2 := by
    rintro ⟨i,j⟩ ha
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp ha
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    have e : j = a := mem_singleton.mp hj
    subst a
    obtain ⟨ha,hb⟩ := mem_recent.mp ha
    have hm : x < rosen i + rosen j ∧ rosen i + rosen j ≤ y :=
      (mem_mates hb).mp hi
    have hjp : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega,rosen_zero] at ha
      omega
    refine ⟨mem_sdiff.mpr ⟨mem_pairs.mpr ⟨?_,hjp,hm.2⟩,?_⟩,ha⟩
    · exact rosen_strict.le_iff_le.mp (by dsimp; omega)
    · intro h
      exact (not_le_of_gt hm.1) (mem_pairs.mp h).2.2
  have bb : ∀ a ∈ block B, a ∈ pairs y \ pairs x ∧ 2*rosen a.2 ≤ y := by
    rintro ⟨i,j⟩ ha
    obtain ⟨hp,hij⟩ := mem_filter.mp ha
    have hi : x < 2*rosen i ∧ 2*rosen i ≤ y := smallRows i (mem_product.mp hp).1
    have hj : x < 2*rosen j ∧ 2*rosen j ≤ y := smallRows j (mem_product.mp hp).2
    have hjp : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega,rosen_zero] at hj
      omega
    refine ⟨mem_sdiff.mpr ⟨mem_pairs.mpr ⟨hij,hjp,by dsimp; omega⟩,?_⟩,hj.2⟩
    intro h
    have hh : rosen i + rosen j ≤ x := (mem_pairs.mp h).2.2
    omega
  have dis : Disjoint A (block B) :=
    disjoint_left.mpr (fun a ha hb => not_le_of_gt (aa a ha).2 (bb a hb).2)
  have inc : A ∪ block B ⊆ pairs y \ pairs x := by
    intro a ha
    exact (mem_union.mp ha).elim (fun h => (aa a h).1) (fun h => (bb a h).1)
  have hc := (card_le_card inc).trans (window k x hx)
  rw [card_union_of_disjoint dis] at hc
  change 2 * (∑ j ∈ recent y, (F (y-rosen j) -
      (if rosen j ≤ x then F (x-rosen j) else 0))) + B.card^2 ≤ _
  rw [← ac]
  have := block_square B
  omega

end
end Erdos954.Max
