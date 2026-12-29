module

public import Erdos954.Normalization

@[expose] public section

set_option autoImplicit false

/-! Row estimates at the current, contact and earlier heights.
Rows above n/2 and those between y/2 and n/2 contribute differently. -/

namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

/-- A piecewise linear majorant of the charge in excess of z + 1.188.
The breakpoints are 0.12 apart. Each coefficient is nonnegative, so
the total charge is bounded by the hinge inequality at the contact. -/
def extra (z : ℝ) : ℝ :=
  12974/120000*max 0 (0.12-z) +
  12575/120000*max 0 (0.24-z) +
  11952/120000*max 0 (0.36-z) +
  11167/120000*max 0 (0.48-z) +
  10271/120000*max 0 (0.6-z) +
  9331/120000*max 0 (0.72-z) +
  8391/120000*max 0 (0.84-z) +
  7489/120000*max 0 (0.96-z) +
  6644/120000*max 0 (1.08-z) +
  5875/120000*max 0 (1.2-z) +
  5446/120000*max 0 (1.32-z) +
  11330/120000*max 0 (1.44-z)

theorem extra_nn (z : ℝ) : 0 ≤ extra z := by
  unfold extra
  have n1 := le_max_left (0:ℝ) (0.12-z)
  have n2 := le_max_left (0:ℝ) (0.24-z)
  have n3 := le_max_left (0:ℝ) (0.36-z)
  have n4 := le_max_left (0:ℝ) (0.48-z)
  have n5 := le_max_left (0:ℝ) (0.6-z)
  have n6 := le_max_left (0:ℝ) (0.72-z)
  have n7 := le_max_left (0:ℝ) (0.84-z)
  have n8 := le_max_left (0:ℝ) (0.96-z)
  have n9 := le_max_left (0:ℝ) (1.08-z)
  have n10 := le_max_left (0:ℝ) (1.2-z)
  have n11 := le_max_left (0:ℝ) (1.32-z)
  have n12 := le_max_left (0:ℝ) (1.44-z)
  linarith only [n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]

/-- The twelve hinge bounds sum to 0.2222362950192 times U.
Rounding up to 0.22224 preserves a saving against the certificate’s 0.2223. -/
theorem extra_bound {U : ℝ} (hu : 0 < U) (j : ℕ) :
    (∑ i ∈ recent (rosen j), extra (N U (rosen j-rosen i))) ≤ 0.22224*U := by
  simp only [extra,sum_add_distrib,← mul_sum]
  linarith only [hu,
    normalized_hinge hu j 0.12 (by norm_num),
    normalized_hinge hu j 0.24 (by norm_num),
    normalized_hinge hu j 0.36 (by norm_num),
    normalized_hinge hu j 0.48 (by norm_num),
    normalized_hinge hu j 0.6 (by norm_num),
    normalized_hinge hu j 0.72 (by norm_num),
    normalized_hinge hu j 0.84 (by norm_num),
    normalized_hinge hu j 0.96 (by norm_num),
    normalized_hinge hu j 1.08 (by norm_num),
    normalized_hinge hu j 1.2 (by norm_num),
    normalized_hinge hu j 1.32 (by norm_num),
    normalized_hinge hu j 1.44 (by norm_num)]

theorem envelope {z J : ℝ} (hz : 0 ≤ z)
    (hs : 1.423^2*J^2 ≤ 1.847^2*(1.423^2+z^2+0.000108))
    (hu : J^2 ≤ 1.847^2*2) : J ≤ z+1.188+extra z := by
  have hn := extra_nn z
  unfold extra at hn ⊢
  have h1 := le_max_right (0:ℝ) (0.12-z)
  have h2 := le_max_right (0:ℝ) (0.24-z)
  have h3 := le_max_right (0:ℝ) (0.36-z)
  have h4 := le_max_right (0:ℝ) (0.48-z)
  have h5 := le_max_right (0:ℝ) (0.6-z)
  have h6 := le_max_right (0:ℝ) (0.72-z)
  have h7 := le_max_right (0:ℝ) (0.84-z)
  have h8 := le_max_right (0:ℝ) (0.96-z)
  have h9 := le_max_right (0:ℝ) (1.08-z)
  have h10 := le_max_right (0:ℝ) (1.2-z)
  have h11 := le_max_right (0:ℝ) (1.32-z)
  have h12 := le_max_right (0:ℝ) (1.44-z)
  have n1 := le_max_left (0:ℝ) (0.12-z)
  have n2 := le_max_left (0:ℝ) (0.24-z)
  have n3 := le_max_left (0:ℝ) (0.36-z)
  have n4 := le_max_left (0:ℝ) (0.48-z)
  have n5 := le_max_left (0:ℝ) (0.6-z)
  have n6 := le_max_left (0:ℝ) (0.72-z)
  have n7 := le_max_left (0:ℝ) (0.84-z)
  have n8 := le_max_left (0:ℝ) (0.96-z)
  have n9 := le_max_left (0:ℝ) (1.08-z)
  have n10 := le_max_left (0:ℝ) (1.2-z)
  have n11 := le_max_left (0:ℝ) (1.32-z)
  rcases le_or_gt z 0.12 with h|m1
  · have hh : J ≤ 6555/120000*z+1.84705 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,hz,mul_nonneg hz (sub_nonneg.mpr h)]
    linarith only [hh,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  rcases le_or_gt z 0.24 with h|m2
  · have hh : J ≤ 19529/120000*z+1.834076 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m1,mul_nonneg (sub_nonneg.mpr m1.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  rcases le_or_gt z 0.36 with h|m3
  · have hh : J ≤ 32104/120000*z+1.808926 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m2,mul_nonneg (sub_nonneg.mpr m2.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  rcases le_or_gt z 0.48 with h|m4
  · have hh : J ≤ 44056/120000*z+1.77307 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m3,mul_nonneg (sub_nonneg.mpr m3.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  rcases le_or_gt z 0.6 with h|m5
  · have hh : J ≤ 55223/120000*z+1.728402 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m4,mul_nonneg (sub_nonneg.mpr m4.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,n4,h5,h6,h7,h8,h9,h10,h11,h12]
  rcases le_or_gt z 0.72 with h|m6
  · have hh : J ≤ 65494/120000*z+1.677047 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m5,mul_nonneg (sub_nonneg.mpr m5.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,n4,n5,h6,h7,h8,h9,h10,h11,h12]
  rcases le_or_gt z 0.84 with h|m7
  · have hh : J ≤ 74825/120000*z+1.621061 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m6,mul_nonneg (sub_nonneg.mpr m6.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,n4,n5,n6,h7,h8,h9,h10,h11,h12]
  rcases le_or_gt z 0.96 with h|m8
  · have hh : J ≤ 83216/120000*z+1.562324 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m7,mul_nonneg (sub_nonneg.mpr m7.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,n4,n5,n6,n7,h8,h9,h10,h11,h12]
  rcases le_or_gt z 1.08 with h|m9
  · have hh : J ≤ 90705/120000*z+1.502412 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m8,mul_nonneg (sub_nonneg.mpr m8.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,n4,n5,n6,n7,n8,h9,h10,h11,h12]
  rcases le_or_gt z 1.2 with h|m10
  · have hh : J ≤ 97349/120000*z+1.442616 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m9,mul_nonneg (sub_nonneg.mpr m9.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,n4,n5,n6,n7,n8,n9,h10,h11,h12]
  rcases le_or_gt z 1.32 with h|m11
  · have hh : J ≤ 103224/120000*z+1.383866 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m10,mul_nonneg (sub_nonneg.mpr m10.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,h11,h12]
  rcases le_or_gt z 1.44 with h|m12
  · have hh : J ≤ 108670/120000*z+1.32396 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hs,h,m11,mul_nonneg (sub_nonneg.mpr m11.le) (sub_nonneg.mpr h)]
    linarith only [hh,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,h12]
  have hh : J ≤ 2.628 := le_of_sq_le_sq (by linarith only [hu]) (by norm_num)
  exact hh.trans (by linarith only [hn,m12])

/-- The extra charge is needed only when the old row length is short. -/
theorem row_growth {U : ℝ} (hu : 0 < U) (hv : 1/U ≤ 0.006)
    {s : ℕ} (he : U^2 = (s:ℝ)) (m : ℕ) (hm : 2 ≤ s) :
    N U (m+s) ≤ N U m + 1.188 + extra (N U m) := by
  by_cases h : s ≤ m
  · have hb := N_local hu (Nat.le_add_right m s) (show m+s ≤ 2*m by omega)
    rw [Nat.cast_add] at hb
    have hl : N U (m+s)-N U m ≤ 1.188 := by
      apply le_of_sq_le_sq _ (by norm_num)
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
      linarith only [hb,he]
    linarith only [hl,extra_nn (N U m)]
  have hs : (F (m+s):ℝ)^2 ≤ 1.847^2*((m:ℝ)+s) := by
    have hh := pow_le_pow_left₀ (by positivity) (Strong.upper (m+s) (by omega)) 2
    rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_add] at hh
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) s]
  have hl : 1.423^2*(m:ℝ) ≤ (F m:ℝ)^2+3 := by
    have hh := density m
    split at hh <;> linarith only [hh]
  have hb : (m:ℝ) ≤ s := Nat.cast_le.mpr (by omega)
  have hc : 3 ≤ 0.000108*U^2 := by
    have hw := (div_le_iff₀ hu).mp hv
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hw 2]
  apply envelope (N_nn hu m)
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
    have h₁ := congrArg (fun u => u^2) (N_mul hu m)
    have h₂ := congrArg (fun u => u^2) (N_mul hu (m+s))
    linarith only [hs,hl,hc,he,h₁,h₂]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
    linarith only [hs,he,hb,congrArg (fun u => u^2) (N_mul hu (m+s))]

end
end Erdos954.Max.Band

namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

/-- Earlier cut for the same row. The extra unit compensates for counting
the origin in F and gives a strict inequality at the boundary. -/
def cut (y s : ℕ) (h : ℝ) : ℕ := y-(⌈h*s⌉₊+1)
def old (t m : ℕ) : ℕ := if m ≤ t then F (t-m) else 0
def past (U : ℝ) (t m : ℕ) : ℝ := old t m/U

variable {n y s : ℕ} {U x e a f : ℝ}

theorem Frame.cut_bounds (h : Frame n y s U x e a f) {b : ℝ}
    (hb : 1 ≤ b) (hu : b ≤ x^2/2) :
    cut y s b ≤ y-s ∧ b*U^2+1 ≤ (y:ℝ)-cut y s b ∧ (y:ℝ)-cut y s b ≤ b*U^2+2 := by
  have he := h.us
  have hy := h.xy
  have hh := h.big
  have hm := h.mid
  have hc : b*(s:ℝ) ≤ ⌈b*s⌉₊ := Nat.le_ceil _
  have hd : (⌈b*s⌉₊:ℝ) < b*s+1 := Nat.ceil_lt_add_one (by
    exact mul_nonneg (by linarith only [hb]) (Nat.cast_nonneg _))
  have hl : s ≤ ⌈b*s⌉₊ := Nat.cast_le.mp (show (s:ℝ) ≤ ⌈b*s⌉₊ by
    linarith only [hc,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) s)])
  have ht : ⌈b*s⌉₊+1 ≤ y := by
    have h₀ : (4:ℝ) ≤ y := by exact_mod_cast (show 4 ≤ y by omega)
    have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg U)
    rw [← he] at hd
    have h₂ : (⌈b*U^2⌉₊:ℝ)+1 ≤ y := by linarith only [hd,h₀,h₁,hy]
    rw [he] at h₂
    exact_mod_cast h₂
  unfold cut
  rw [Nat.cast_sub ht,Nat.cast_add,Nat.cast_one,he]
  exact ⟨by omega,by linarith only [hc],by linarith only [hd]⟩

/-- t is the old offset (inclusive) measured in units of s. -/
def offset (U : ℝ) (y m : ℕ) : ℝ := (((y-m:ℕ):ℝ)+1)/U^2

theorem Frame.offset_eq (h : Frame n y s U x e a f) {m : ℕ} (hm : m ≤ y) :
    offset U y m*U^2 = (y:ℝ)-m+1 := by
  unfold offset
  rw [div_mul_cancel₀ _ (sq_pos_of_pos h.pos).ne',Nat.cast_sub hm]

theorem Frame.offset_old (h : Frame n y s U x e a f) {m : ℕ} (hm : m ≤ y)
    (ht : 1 ≤ offset U y m) :
    1.423^2*offset U y m ≤ (N U (y-m))^2 := by
  have h₁ := h.offset_eq hm
  have hs := h.us
  have hb : (29000:ℝ) ≤ s := by exact_mod_cast h.big
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg U)
  have he : ((y-m:ℕ):ℝ) = y-(m:ℝ) := Nat.cast_sub hm
  have hv : 13 ≤ y-m := by
    have : (13:ℝ) ≤ ((y-m:ℕ):ℝ) := by linarith only [h₁,hs,hb,hh,he]
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.pos)
  linarith only [h₁,he,N_lo h.pos hv]

theorem Frame.offset_past (h : Frame n y s U x e a f) {b : ℝ}
    (hb : 1 ≤ b) (hu : b ≤ x^2/2) {m : ℕ} (hm : m ≤ y) :
    past U (cut y s b) m = 0 ∨
      b ≤ offset U y m ∧ (past U (cut y s b) m)^2 ≤ 1.847^2*(offset U y m-b) := by
  obtain ⟨_,hc,_⟩ := h.cut_bounds hb hu
  by_cases he : m ≤ cut y s b
  · right
    have hw : past U (cut y s b) m = N U (cut y s b-m) := by
      simp only [past,old,ite_eq_left he,N]
    have h₁ := N_hi h.pos (cut y s b-m)
    rw [Nat.cast_sub he] at h₁
    rw [hw]
    constructor
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.pos)
      linarith only [hc,h.offset_eq hm,show (m:ℝ) ≤ cut y s b from Nat.cast_le.mpr he]
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.pos)
      linarith only [h₁,hc,h.offset_eq hm]
  · left; simp [past,old,he]

/-- At the contact, the small square of rows between the two half-heights
must be deducted from the available window. -/
theorem Frame.window {k : ℕ} (h : Frame n (rosen k) s U x e a f) {b : ℝ}
    (hb : 1 ≤ b) (hu : b ≤ x^2/2) :
    (∑ i ∈ recent (rosen k), N U (rosen k-rosen i)) -
      (∑ i ∈ recent (rosen k), past U (cut (rosen k) s b) (rosen i)) ≤
      U*(b + 2*(1/U)^2 - f^2/2) := by
  let y := rosen k
  let w := cut y s b
  have ⟨hw,_,hw'⟩ := h.cut_bounds hb hu
  change w ≤ y-s at hw
  change (y:ℝ)-w ≤ _ at hw'
  have hy : w ≤ y := by omega
  let B := indices (y/2) \ indices ((y-s)/2)
  have hB : B.card + F ((y-s)/2) = F (y/2) :=
    card_sdiff_add_card_eq_card (indices_mono (by omega))
  have hB' : (B.card:ℝ) + F ((y-s)/2) = F (y/2) := by exact_mod_cast hB
  have hBc : (B.card:ℝ) = f*U := by
    have hq : (F (y/2):ℝ) = (x+e)*U := (N_mul h.pos _).symm.trans (by rw [h.q])
    have hr : (F ((y-s)/2):ℝ) = (x+e-f)*U := (N_mul h.pos _).symm.trans (by rw [h.r])
    linarith only [hB',hq,hr]
  have hwB : ∀ i ∈ B, w < 2*rosen i ∧ 2*rosen i ≤ y := by
    intro i hi
    simp only [B,mem_sdiff,mem_indices] at hi
    omega
  have hwin : 2*(∑ i ∈ recent y, (F (y-rosen i)-old w (rosen i))) + B.card^2 ≤
      2*(y-w) := window_discount k w hy B hwB
  have he (i : ℕ) : old w (rosen i) ≤ F (y-rosen i) := by
    unfold old
    split
    · apply F_mono; omega
    · omega
  have ht : 2*(∑ i ∈ recent y, ((F (y-rosen i)-old w (rosen i):ℕ):ℝ))+(B.card:ℝ)^2 ≤
      2*((y-w:ℕ):ℝ) := by exact_mod_cast hwin
  simp only [Nat.cast_sub (he _),sum_sub_distrib,hBc,Nat.cast_sub hy] at ht
  have hp := h.pos
  have hv : U^2*(1/U)^2 = 1 := by field_simp
  change (∑ i ∈ recent y, N U (y-rosen i)) - (∑ i ∈ recent y, past U w (rosen i)) ≤ _
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul,sum_mul,sum_mul]
  simp only [N,past,div_mul_cancel₀ _ hp.ne']
  linarith only [ht,hw',hv]

end
end Erdos954.Max.Band

namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

/-- Charge shared by both groups, at an old length z and an earlier length w.
The shortfall below k is bounded on summation by normalized_hinge.
The negative term uses the lower bound on earlier lengths from Frame.window. -/
def charge (c d k z w : ℝ) :=
  (1+d)*z-c*w+d*max 0 (k-z)+extra z

variable {n y s : ℕ} {U x e a f c d k L l p u : ℝ}

theorem free_charge (hd : 0 ≤ d) {z w J : ℝ}
    (hw : c = 0 ∨ w = 0) (hj : J ≤ z+1.188+extra z) :
    J ≤ charge c d k z w+(1.188-d*k) := by
  have hh : c*w = 0 := mul_eq_zero.mpr hw
  unfold charge
  linarith only [hh,hj,mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (k-z)) hd]

theorem Frame.large_row (h : Frame n y s U x e a f) {m : ℕ} (hm : m ≤ y) (ha : n < 2*m)
    (hw : Works x e a f c d k L l p u) :
    N U (n-m) ≤ charge c d k (N U (y-m)) (past U (cut y s (x^2/2-L)) m)+(1.188-d*k) := by
  have hs := h.sum
  have hb := h.big
  have ht := h.mid
  have hp := h.pos
  have hu := sq_pos_of_pos hp
  have hj : N U (n-m) ≤ N U (y-m)+1.188+extra (N U (y-m)) := by
    rw [show n-m = y-m+s by omega]
    exact row_growth hp h.small h.us _ (by omega)
  rcases hw.row with hc|hr
  · exact free_charge hw.dp (.inl hc) hj
  rcases h.offset_past hw.hh (by linarith only [hw.ll]) hm with hc|⟨hl,hh⟩
  · exact free_charge hw.dp (.inr hc) hj
  let t := offset U y m
  have te : t*U^2 = (y:ℝ)-m+1 := h.offset_eq hm
  have tn : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 1) (hw.hh.trans hl)
  have he : ((n-m:ℕ):ℝ) = y+(s:ℝ)-m := by
    rw [Nat.cast_sub (show m ≤ n by omega),hs,Nat.cast_add]
  have hv : N U (n-m) ≤ x+e+a := by rw [← h.p]; exact N_mono hp (by omega)
  have hv' : x+e-f < N U (n-m) → x^2/2-1.5 ≤ t := by
    intro hi
    have hc : (y-s)/2 < n-m := lt_of_not_ge (fun hl' =>
      hi.not_ge ((N_mono hp hl').trans_eq h.r))
    have hd : (y:ℝ)-s ≤ 2*((n-m:ℕ):ℝ) := by
      rw [← Nat.cast_sub (show s ≤ y by omega)]
      exact_mod_cast (show y-s ≤ 2*(n-m) by omega)
    apply le_of_mul_le_mul_right _ hu
    linarith only [hd,he,h.us,h.xy,te]
  have hv'' : x+e < N U (n-m) → (N U (n-m)-(x+e))^2 ≤ 1.188^2*(t+1-x^2/2) := by
    intro hi
    have hc : y/2 < n-m := lt_of_not_ge (fun hl' => hi.not_ge ((N_mono hp hl').trans_eq h.q))
    have hh' := N_local hp hc.le (show n-m ≤ 2*(y/2) by omega)
    rw [h.q] at hh'
    apply le_of_mul_le_mul_right _ hu
    linarith only [hh',he,h.us,h.xy,te,(half_ineq y).2]
  have hz : 1.423*Real.sqrt t ≤ N U (y-m) := by
    apply le_of_sq_le_sq _ (N_nn hp _)
    rw [mul_pow,Real.sq_sqrt tn]
    exact h.offset_old hm (hw.hh.trans hl)
  have hz' : past U (cut y s (x^2/2-L)) m ≤ 1.847*Real.sqrt (t-(x^2/2-L)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hl)]
    exact hh
  have hg := hr t (N U (n-m)) hl hv hv' hv''
  unfold charge
  linarith only [hg,mul_le_mul_of_nonneg_left hz (add_nonneg (by norm_num : (0:ℝ) ≤ 1) hw.dp),
    mul_le_mul_of_nonneg_left hz' hw.cp,extra_nn (N U (y-m)),
    mul_nonneg hw.dp (le_max_left (0:ℝ) (k-N U (y-m)))]

/-- Cauchy's inequality with a possibly degenerate coefficient. -/
theorem penalty {z w t b : ℝ} (hz : 0 ≤ z)
    (hl : 0 ≤ l) (hd : (1.847*c)^2 ≤ (1.423*l)^2)
    (hp : p^2 ≤ ((1.423*l)^2-(1.847*c)^2)*b)
    (hb : 1 ≤ b) (hs : 1.423^2*t ≤ z^2) (hw : w^2 ≤ 1.847^2*(t-b)) :
    p + c*w ≤ l*z := by
  apply le_of_sq_le_sq _ (mul_nonneg hl hz)
  let D := (1.423*l)^2-(1.847*c)^2
  rcases eq_or_lt_of_le hd with h|h
  · have hh : p = 0 := by
      have hh' : p^2 ≤ 0 := by rw [h,sub_self,zero_mul] at hp; exact hp
      nlinarith only [hh']
    subst p
    have h₂ : 0 ≤ b := by linarith only [hb]
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg l),
      mul_le_mul_of_nonneg_left hw (sq_nonneg c),
      congrArg (fun r => r*t) h,mul_nonneg (sq_nonneg c) h₂]
  · have hp' : 0 < D := sub_pos.mpr h
    apply le_of_mul_le_mul_left _ (show 0 < 1.847^2*D by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1.847^2*(1.423*l)^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ D*(1.423*l)^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1.847^2*D*l^2 by positivity)
    have h₄ := sq_nonneg (1.847^2*c*p-D*w)
    unfold D at h₂ h₃ h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄]

theorem Frame.small_row (h : Frame n y s U x e a f) {m : ℕ} (hm : m ≤ y)
    (ha : 2*m ≤ n) (hw : Works x e a f c d k L l p u) :
    (1+d-l)*(x+e-f)+p ≤
      charge c d k (N U (y-m)) (past U (cut y s (x^2/2-L)) m) := by
  have hs := h.sum
  have ht : x^2/2-L ≤ offset U y m := by
    have hh : 2*(m:ℝ) ≤ (y:ℝ)+s := by exact_mod_cast (show 2*m ≤ y+s by omega)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.pos)
    linarith only [hh,h.offset_eq hm,h.xy,h.us,
      mul_le_mul_of_nonneg_right hw.ll (sq_nonneg U)]
  have hw' : (past U (cut y s (x^2/2-L)) m)^2 ≤ 1.847^2*(offset U y m-(x^2/2-L)) := by
    rcases h.offset_past hw.hh (by linarith only [hw.ll]) hm with he|he
    · rw [he]; linarith only [ht]
    · exact he.2
  have hl : x+e-f ≤ N U (y-m) := by rw [← h.r]; exact N_mono h.pos (by omega)
  have h₁ := penalty (N_nn h.pos _) hw.lp hw.ds hw.ps hw.hh (h.offset_old hm (hw.hh.trans ht)) hw'
  unfold charge
  linarith only [h₁,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hw.lu),extra_nn (N U (y-m)),
    mul_nonneg hw.dp (le_max_left (0:ℝ) (k-N U (y-m)))]

end
end Erdos954.Max.Band
