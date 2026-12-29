module

public import Erdos954.Potential

@[expose] public section

set_option autoImplicit false

/-! Reduction to the central range, with y the last contact and s = n-y.
Only 3y < 100s < 32y above the checked prefix remains for the certificate. -/

namespace Erdos954.Max
open Finset

theorem paid_universal (n : ℕ) : Paid n :=
  Discrete.induction_paid (paid_down Pack.Base1600.base_case (by decide)) n

theorem terminal_universal (k : ℕ) (E : Finset ℕ) (ht : Terminal (rosen k) E) :
    (E.card : ℝ) ≤ 119/100 * Real.sqrt (cost (rosen k) E) :=
  by linarith only [subset_exact k E ht (paid_universal _),Real.sqrt_nonneg (cost (rosen k) E:ℝ)]

theorem local_universal (l h : ℕ) (hl : h ≤ l) :
    (F (l+h) : ℝ) ≤ F l + 119/100 * Real.sqrt h :=
  local_exact l h hl (paid_universal _)

theorem upper_universal (n : ℕ) (h : 2 ≤ n) :
    (F n : ℝ) ≤ 1.84827 * Real.sqrt n := by
  linarith only [upper_exact n h (paid_universal _)]

end Erdos954.Max

namespace Erdos954.Max.Strong
open Finset
noncomputable section
theorem upper (n : ℕ) (h : 2 ≤ n) :
    (F n:ℝ) ≤ 1.846983 * Real.sqrt n := by
  linarith only [upper_sharp n h (paid_universal _)]

theorem local_bound (l h : ℕ) (hl : h ≤ l) :
    (F (l+h):ℝ) ≤ F l + 1.188 * Real.sqrt h := by
  linarith only [local_sharp l h hl (paid_universal _)]

theorem hinge_all (j : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    (∑ i ∈ recent (rosen j), max 0 (k - (F (rosen j - rosen i) : ℝ))) ≤
      (1188/1000)^2*k^2/4 := hinge_exact j (paid_universal _) k hk

end
end Erdos954.Max.Strong

namespace Erdos954.Max
open Finset
noncomputable section
set_option maxHeartbeats 1100000

theorem F_mono : Monotone F := fun _ _ h => card_le_card (indices_mono h)

/-- Exchange both coordinates in a rectangular band. The two thresholds
may sum to n-1, which treats odd midpoints without a parity exception. -/
theorem low_band {n l d : ℕ} (h : l+d ≤ n) (h' : n ≤ l+d+1) :
    cost n (indices l) = F d * F l + cost n (indices n \ indices d) := by
  let B := fun i j => if rosen i + rosen j ≤ n then 1 else (0:ℕ)
  have he : cost n (indices l) = ∑ i ∈ indices l, ∑ j ∈ indices n, B i j := by
    apply sum_congr rfl
    intro i hi
    have := mem_indices.mp hi
    have eq : (indices n).filter (fun j => rosen i + rosen j ≤ n) = indices (n-rosen i) := by
      ext j; rw [mem_filter,mem_indices,mem_indices]; omega
    unfold B
    rw [sum_boole,eq,Nat.cast_id]
    rfl
  rw [he,sum_comm,← sum_sdiff (s₁:=indices d) (s₂:=indices n) (indices_mono (by omega)),add_comm]
  congr 1
  · have eq : ∀ j ∈ indices d, ∑ i ∈ indices l, B i j = F l := by
      intro j hj
      have := mem_indices.mp hj
      have all : ∀ i ∈ indices l, B i j = 1 := by
        intro i hi
        unfold B
        exact ite_eq_left (by have := mem_indices.mp hi; omega)
      rw [sum_const_nat all,mul_one]; rfl
    exact sum_const_nat eq
  · apply sum_congr rfl
    intro j hj
    simp only [mem_sdiff,mem_indices] at hj
    have eq : (indices l).filter (fun i => rosen i + rosen j ≤ n) = indices (n-rosen j) := by
      ext i; rw [mem_filter,mem_indices,mem_indices]; omega
    unfold B
    rw [sum_boole,eq,Nat.cast_id]
    rfl

theorem ordered_count (n : ℕ) :
    cost n (indices n) + F (n/2) = 2*(solutionCount n+1) := by
  have he : cost n (recent n) + cost n (indices (n/2)) = cost n (indices n) :=
    sum_sdiff (indices_mono (Nat.div_le_self _ _))
  have hl := low_band (n:=n) (l:=n/2) (d:=n/2) (by omega) (by omega)
  change cost n (indices (n/2)) = _ + cost n (recent n) at hl
  linarith only [he,hl,half_split n]

theorem ordered_bands {n k : ℕ} (lastAt : LastAt n k) (s : ℕ)
    (hs : n = rosen k+s) (hsmall : 2*s ≤ rosen k) :
    let y := rosen k
    let B := indices (y-s) \ indices s
    let E := indices y \ indices (y-s)
    2*(solutionCount n+1) + cost y B + 2*cost y E + F (y/2) =
      2*(y+1) + cost n B + cost n E + E.card * F s + F (n/2) := by
  let y := rosen k
  let B := indices (y-s) \ indices s
  let E := indices y \ indices (y-s)
  have hy : n = y+s := hs
  have hsmall' : 2*s ≤ y := hsmall
  have split : ∀ t, cost t E + (cost t B + cost t (indices s)) = cost t (indices y) := by
    intro t
    unfold cost B E
    rw [sum_sdiff (indices_mono (by omega : s ≤ y-s)),
        sum_sdiff (indices_mono (by omega : y-s ≤ y))]
  have hh : cost n (indices s) = F y * F s := by
    rw [low_band (d:=y) (by omega) (by omega),same_indices lastAt]
    simp [y,cost]
  have hl : cost y (indices s) = F (y-s) * F s + cost y E :=
    low_band (by omega) (by omega)
  have hc : E.card + F (y-s) = F y := card_sdiff_add_card_eq_card (indices_mono (Nat.sub_le _ _))
  have hp := congrArg (fun z => z*F s) hc
  have hn := ordered_count n
  rw [same_indices lastAt] at hn
  have ho := ordered_count y
  have hpin : solutionCount y = y := pin k
  rw [hpin] at ho
  change 2*(solutionCount n+1) + cost y B + 2*cost y E + F (y/2) =
      2*(y+1) + cost n B + cost n E + E.card * F s + F (n/2)
  change cost n (indices y) + F (n/2) = _ at hn
  linarith only [hh,hl,hp,hn,ho,split n,split y]

end
end Erdos954.Max

/-! Two quadratic estimates outside the central range. -/
namespace Erdos954.Max
noncomputable section
set_option maxHeartbeats 850000

theorem exterior_poly {u : ℝ} (hu : 0 ≤ u) (out : u^2 ≤ 3/100 ∨ 32/100 ≤ u^2) :
    27/1000 < 1/3 + (7/3 + 63/100)*u^2 - 119/100*(18484/10000)*u - 12/8000 := by
  rcases out with hl | hr
  · have h1 : u ≤ 174/1000 := by nlinarith
    nlinarith only [h1, sq_nonneg (u-174/1000)]
  · have h1 : 565/1000 ≤ u := by nlinarith
    nlinarith only [h1, sq_nonneg (u-565/1000)]

end
end Erdos954.Max

namespace Erdos954.Max
open Finset
noncomputable section
set_option maxHeartbeats 1100000

theorem middle_rows {n y s : ℕ} (h : n = y+s) :
    (cost n (indices (y-s) \ indices s):ℝ) ≤
    cost y (indices (y-s) \ indices s) +
      ((indices (y-s) \ indices s).card:ℝ)*(1.19*Real.sqrt s) := by
  let B := indices (y-s) \ indices s
  have hh : ∑ i ∈ B, (F (n-rosen i):ℝ) ≤
      ∑ i ∈ B, ((F (y-rosen i):ℝ) + 1.19*Real.sqrt s) := by
    refine sum_le_sum ?_
    intro i hi
    simp only [B,mem_sdiff,mem_indices] at hi
    rw [show n-rosen i = y-rosen i+s by omega]
    linarith only [local_universal (y-rosen i) s (by omega)]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum] at hh
  exact hh

theorem chord_row {d s : ℕ} (hd : d ≤ s) (hs : 2 ≤ s) :
    (F (d+s):ℝ) ≤ 1.84827*Real.sqrt s + 0.5415*F d + 0.271 := by
  have hm : Real.sqrt (d:ℝ) ≤ Real.sqrt s := Real.sqrt_le_sqrt (Nat.cast_le.mpr hd)
  have he : Real.sqrt ((d+s:ℕ):ℝ) ≤ Real.sqrt s + 0.41422*Real.sqrt d := by
    apply (Real.sqrt_le_iff).mpr
    rw [Nat.cast_add]
    refine ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),
      Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) s),
      mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (d:ℝ)),Nat.cast_nonneg (α:=ℝ) d]
  linarith only [upper_universal (d+s) (by omega),he,Discrete.count_lower d,Real.sqrt_nonneg (d:ℝ)]

theorem end_rows {n y s : ℕ} (h : n = y+s) (hs : 2 ≤ s) :
    (cost n (indices y \ indices (y-s)):ℝ) ≤
    ((indices y \ indices (y-s)).card:ℝ)*(1.84827*Real.sqrt s + 0.271) +
      0.5415*cost y (indices y \ indices (y-s)) := by
  let E := indices y \ indices (y-s)
  have hh : ∑ i ∈ E, (F (n-rosen i):ℝ) ≤
      ∑ i ∈ E, ((1.84827*Real.sqrt s + 0.271) + 0.5415*F (y-rosen i)) := by
    refine sum_le_sum ?_
    intro i hi
    simp only [E,mem_sdiff,mem_indices] at hi
    rw [show n-rosen i = y-rosen i+s by omega]
    linarith only [chord_row (d:=y-rosen i) (by omega : y-rosen i ≤ s) hs]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,← Nat.cast_sum] at hh
  exact hh

theorem end_card {k s : ℕ} (hr : 2*s ≤ rosen k) :
    let E := indices (rosen k) \ indices (rosen k-s)
    ((E.card:ℝ) ≤ 1.19*Real.sqrt s) ∧
    (E.card:ℝ)^2 ≤ 1.19^2*(cost (rosen k) E:ℝ) := by
  let y := rosen k
  let E := indices y \ indices (y-s)
  have h : 2*s ≤ y := hr
  have term : Terminal y E := by
    intro i hi
    simp only [E,mem_sdiff,mem_indices] at hi
    omega
  have a : (E.card:ℝ)+F (y-s) = F y := by
    exact_mod_cast (show E.card + F (y-s) = F y from card_sdiff_add_card_eq_card
      (indices_mono (Nat.sub_le _ _)))
  constructor
  · have hb := local_universal (y-s) s (by omega)
    rw [Nat.sub_add_cancel (by omega : s ≤ y)] at hb
    change (E.card:ℝ) ≤ _
    linarith only [hb,a]
  · have hc := pow_le_pow_left₀ (by positivity) (terminal_universal k E term) 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hc
    exact hc.trans_eq (by change _ = 1.19^2*(cost (rosen k) E:ℝ); ring)

theorem diagonal_inc {n y s : ℕ} (h : n = y+s) (hs : 2*s ≤ y) :
    (F (n/2):ℝ) ≤ F (y/2) + 1.19*Real.sqrt s := by
  have H := local_universal (y/2) s (by omega)
  have hh : (F (n/2):ℝ) ≤ F (y/2+s) := Nat.cast_le.mpr (F_mono (by omega))
  linarith only [hh,H]

theorem band_identity {n k s : ℕ} (lastAt : LastAt n k) (hs : n = rosen k+s)
    (hsmall : 2*s ≤ rosen k) :
    let y := rosen k
    let B := indices (y-s) \ indices s
    let E := indices y \ indices (y-s)
    2*((solutionCount n:ℝ)+1) + cost y B + 2*cost y E + F (y/2) =
      2*((y:ℝ)+1) + cost n B + cost n E + (E.card:ℝ) * F s + F (n/2) := by
  exact_mod_cast ordered_bands lastAt s hs hsmall

theorem band_card {y s : ℕ} (h : 2*s ≤ y) :
    ((indices (y-s) \ indices s).card:ℝ) + F s +
      ((indices y \ indices (y-s)).card:ℝ) = F y := by
  have ha : (indices (y-s) \ indices s).card + F s = F (y-s) :=
    card_sdiff_add_card_eq_card (indices_mono (by omega))
  have hb : (indices y \ indices (y-s)).card + F (y-s) = F y :=
    card_sdiff_add_card_eq_card (indices_mono (Nat.sub_le _ _))
  exact_mod_cast (show (indices (y-s) \ indices s).card + F s +
    (indices y \ indices (y-s)).card = F y by omega)

end
end Erdos954.Max

namespace Erdos954.Max
open Finset
noncomputable section
set_option maxHeartbeats 1300000

theorem band_quadratic {U L H : ℝ} (h : L^2 ≤ 1.19^2*H) :
    2.07227*L*U-1.4585*H ≤ (1.19*1.414-0.64)*U^2 := by
  linarith only [h, sq_nonneg (2*1.4585*L-1.19^2*2.07227*U),sq_nonneg U]

theorem band_bound {n k s : ℕ} (h : LastAt n k) (hs : n = rosen k+s)
    (hl : 2 ≤ s) (hr : 2*s ≤ rosen k) :
    2*((solutionCount n:ℝ)-rosen k) ≤
      2.19945 * Real.sqrt (rosen k) * Real.sqrt s - 0.64*s + 2.2*Real.sqrt s := by
  let y := rosen k
  let B := indices (y-s) \ indices s
  let E := indices y \ indices (y-s)
  let U := Real.sqrt (s:ℝ)
  let S := Real.sqrt (y:ℝ)
  have hc : 2*((solutionCount n:ℝ)+1) + cost y B + 2*cost y E + F (y/2) =
      2*((y:ℝ)+1) + cost n B + cost n E + (E.card:ℝ) * F s + F (n/2) :=
    band_identity h hs hr
  have hh : (B.card:ℝ) + F s + E.card = F y := band_card hr
  have up : 0 ≤ U := Real.sqrt_nonneg _
  have sp : 0 ≤ S := Real.sqrt_nonneg _
  have hk : (F y:ℝ) ≤ 1.84827*S := upper_universal _ (by unfold y; omega)
  have h1 : (cost n B:ℝ) ≤ cost y B + B.card*(1.19*U) := middle_rows hs
  have h2 : (cost n E:ℝ) ≤ E.card*(1.84827*U + 0.271) + 0.5415*cost y E := end_rows hs hl
  have hd : (F (n/2):ℝ) ≤ F (y/2) + 1.19*U := diagonal_inc hs hr
  have he : (E.card:ℝ) ≤ 1.19*U := (end_card hr).1
  have hq : 2.07227*(E.card:ℝ)*U-1.4585*cost y E ≤ (1.19*1.414-0.64)*U^2 :=
    band_quadratic (end_card hr).2
  have ha : 1.414*U ≤ (F s:ℝ)+1/2 := Discrete.count_lower s
  have hs2 : U^2 = (s:ℝ) := Real.sq_sqrt (by positivity)
  change 2*((solutionCount n:ℝ)-y) ≤ 2.19945*S*U - 0.64*s + 2.2*U
  linarith only [hc,h1,h2,hd,he,hq,hs2,congrArg (fun x => x*U) hh,
    mul_le_mul_of_nonneg_right hk up, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr he),
    Nat.cast_nonneg (α:=ℝ) E.card, mul_nonneg sp up,up]

theorem separated_outside {n k s : ℕ} (h : LastAt n k) (hs : n = rosen k+s)
    (hl : 2 ≤ s) (hr : 2*s ≤ rosen k) (hy : 640000 ≤ rosen k)
    (hout : 100*s ≤ 3*rosen k ∨ 32*rosen k ≤ 100*s) :
    200000*solutionCount n < 233333*n := by
  let y := rosen k
  let U := Real.sqrt (s:ℝ)
  let S := Real.sqrt (y:ℝ)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hS : 800 ≤ S := Real.le_sqrt_of_sq_le
    (by norm_num; exact_mod_cast hy)
  have hS' : 0 < S := by linarith
  have h1 : U^2 = (s:ℝ) := Real.sq_sqrt (by positivity)
  have h2 : S^2 = (y:ℝ) := Real.sq_sqrt (by positivity)
  have h3 : U ≤ S := Real.sqrt_le_sqrt (Nat.cast_le.mpr (by unfold y; omega))
  have ho : (U/S)^2 ≤ 3/100 ∨ 32/100 ≤ (U/S)^2 := by
    rw [div_pow,h1]
    rcases hout with a|a
    · have h' : 100*(s:ℝ) ≤ 3*y := by exact_mod_cast a
      left; rw [div_le_iff₀ (by positivity)]; linarith
    · have h' : 32*(y:ℝ) ≤ 100*s := by exact_mod_cast a
      right; rw [le_div_iff₀ (by positivity)]; linarith
  have he := exterior_poly (show 0 ≤ U/S by positivity) ho
  have hx : 27/1000*S^2 < 1/3*S^2 + (7/3+63/100)*U^2 -
      119/100*(18484/10000)*U*S-12/8000*S^2 := by
    have := mul_lt_mul_of_pos_right he (sq_pos_of_pos hS')
    field_simp at this
    linarith only [this]
  have hb : 2*((solutionCount n:ℝ)-y) ≤ 2.19945*S*U - 0.64*s + 2.2*U := band_bound h hs hl hr
  have hn : (n:ℝ) = y+(s:ℝ) := by exact_mod_cast hs
  have goal : 200000*(solutionCount n:ℝ) < 233333*n := by
    linarith only [h1,h2,h3,hx,hb,hn,mul_le_mul_of_nonneg_left hS hS'.le,
      mul_nonneg hU hS'.le,sq_nonneg U,hS']
  exact_mod_cast goal

end
end Erdos954.Max

namespace Erdos954.Max
set_option maxHeartbeats 950000

theorem separated_far {n k : ℕ} (h : LastAt n k) (hn : 1000000 ≤ n)
    (hy : 3*rosen k ≤ 2*n) : 200000*solutionCount n < 233333*n := by
  have ht : 2*((solutionCount n:ℝ)+1) ≤ (F n:ℝ)*(F n+1:ℝ) := by
    exact_mod_cast full_triangle n
  have hb : (F n:ℝ) = F (rosen k) := by exact_mod_cast congrArg Finset.card (same_indices h)
  have hc : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1000 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hh : 3*(rosen k:ℝ) ≤ 2*n := by exact_mod_cast hy
  have hr : Real.sqrt ((rosen k:ℝ)+1) ≤ 0.817 * Real.sqrt n := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith only [hc,hh]⟩
  have hK : (F n:ℝ)+1 ≤ 1.52*Real.sqrt n := by
    linarith only [hs,hb,hr,Discrete.upper_succ (paid_universal n) h.1]
  have hq := pow_le_pow_left₀ (by positivity) hK 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hq
  have goal : 200000*(solutionCount n:ℝ) < 233333*n := by
    linarith only [ht,hq,hc,Nat.cast_nonneg (α:=ℝ) (F n)]
  exact_mod_cast goal

def Central (n k : ℕ) : Prop :=
  LastAt n k ∧ 3*rosen k < 100*(n-rosen k) ∧ 100*(n-rosen k) < 32*rosen k

theorem separated_or_central {n k : ℕ} (hn : 1000000 ≤ n) (h : LastAt n k) :
    200000*solutionCount n < 233333*n ∨ Central n k := by
  by_cases far' : 3*rosen k ≤ 2*n
  · exact .inl (separated_far h hn far')
  have := h.1
  by_cases near : n-rosen k ≤ 1
  · exact .inl (separated_near (by omega) h (by omega) (Or.inr near))
  by_cases outer : 100*(n-rosen k) ≤ 3*rosen k ∨ 32*rosen k ≤ 100*(n-rosen k)
  · exact .inl (separated_outside h (Nat.add_sub_of_le h.1).symm (by omega) (by omega) (by omega) outer)
  · exact .inr ⟨h,by omega,by omega⟩

theorem separation_reduction {N : ℕ} (hn : 1000000 ≤ N) (base : UpTo N)
    (mid : ∀ n k : ℕ, N < n → Central n k → 200000*solutionCount n < 233333*n)
    (n : ℕ) (hp : 0 < n) (hne : n ≠ 6) : 200000*solutionCount n < 233333*n := by
  by_cases small : n ≤ N
  · exact base n small hp hne
  obtain ⟨k,h⟩ := last_exists n
  exact (separated_or_central (by omega) h).elim id (mid n k (by omega))

end Erdos954.Max

namespace Erdos954.Max
open Finset
set_option maxHeartbeats 1300000

theorem lower_large {n : ℕ} (hn : 1000000 ≤ n) :
    1.423*Real.sqrt ((n:ℝ)+1) ≤ (F n:ℝ) := by
  let S := Real.sqrt ((n:ℝ)+1)
  let K : ℝ := F n
  have he : S^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1000 ≤ S := Real.le_sqrt_of_sq_le (by linarith)
  have hp : 0 < S := by linarith
  have hs' : 0.99*S ≤ Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    linarith only [he,hn']
  have hl : 1.36*S ≤ K := by
    unfold K
    linarith only [hs',hs,Discrete.count_lower n]
  by_contra! h
  have hb : K ≤ 1.423*S := h.le
  let L := ⌊0.115*S⌋₊
  have u : (L:ℝ) ≤ 0.115*S := Nat.floor_le (by positivity)
  have v : 0.115*S < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : (L:ℝ) ≤ K := by linarith
  have hL : L ≤ F n := Nat.cast_le.mp hx
  have hc := Discrete.corner (paid_universal n) hs he le_rfl L hL
  have hr := Discrete.total_real (n:=n) le_rfl
  simp only [sdiff_self,bot_eq_empty,sum_empty,add_zero] at hr
  have low : (n:ℝ) ≤ solutionCount n := Nat.cast_le.mpr (covers n)
  have high : S^2 ≤ K*(K+1)/2-L*(2*K-2.614*S-L) := by
    unfold K
    linarith only [hc,hr,low,he]
  have hd : 0 ≤ 2*K-2.614*S := by linarith
  have ha := mul_le_mul_of_nonneg_right (show 0.115*S-1 ≤ (L:ℝ) by linarith) hd
  have hm := pow_le_pow_left₀ (by positivity) u 2
  have hh : S ≤ S^2/1000 := by nlinarith only [mul_le_mul_of_nonneg_left hs hp.le]
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl),ha,hm,hh,hb,hp,
    mul_le_mul_of_nonneg_left hb hp.le,mul_le_mul_of_nonneg_left hl hp.le,high]

end Erdos954.Max

namespace Erdos954.Max
open Finset
/-- At height t, a cut at l leaves at most F(t-l) choices per high row. -/
theorem midpoint_constraint {l t : ℕ} (h : l ≤ t) :
    2*(t:ℝ) ≤ (F l:ℝ)*(F l+1:ℝ) + 2*((F t:ℝ)-F l)*F (t-l) := by
  have hpre : (∑ i ∈ range (F l), (Discrete.length t i:ℝ)) ≤ F l*(F l+1:ℝ)/2 := by
    rw [← Discrete.sum_rank]; exact sum_le_sum (fun i _ => Discrete.length_tri _ i)
  have hp : (∑ j ∈ indices t \ indices l, (Discrete.length t j:ℝ)) ≤
      ∑ _j ∈ indices t \ indices l, (F (t-l):ℝ) := by
    apply sum_le_sum
    intro j hj
    simp only [mem_sdiff,mem_indices] at hj
    exact Nat.cast_le.mpr ((min_le_right (j+1) _).trans (F_mono (by omega : t-rosen j ≤ t-l)))
  have hb : ((indices t \ indices l).card:ℝ) + F l = F t := by
    exact_mod_cast (show (indices t \ indices l).card+F l = F t from
      card_sdiff_add_card_eq_card (indices_mono h))
  rw [sum_const,nsmul_eq_mul,eq_sub_iff_add_eq.mpr hb] at hp
  have hc : (t:ℝ) ≤ solutionCount t := Nat.cast_le.mpr (covers t)
  linarith only [hpre,hp,hc,Discrete.total_real h]

end Erdos954.Max
