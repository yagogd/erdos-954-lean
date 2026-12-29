module

public import Erdos954.Geometry

@[expose] public section

set_option autoImplicit false

/-! Let U = √s and x = √y/U. At the half-heights of y, y+s and y-s,
the counts divided by U are x+e, x+e+a and x+e-f, respectively. -/

namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

/- Squared lower estimate. Only the small offsets need an additive error. -/
open Pack.Base1600 in
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 90000 in
theorem prefix_density : ∀ i < 1600,
    1423^2*marks (i+1) ≤ (1000*(i+1))^2 + (if 5 ≤ i then 0 else 3000000) := by
  decide +kernel

theorem density (n : ℕ) :
    1.423^2*((n:ℝ)+1) ≤ (F n:ℝ)^2 + (if 13 ≤ n then 0 else 3) := by
  by_cases hn : 1000000 ≤ n
  · rw [ite_eq_left (show 13 ≤ n by omega),add_zero]
    have h := pow_le_pow_left₀ (by positivity) (lower_large hn) 2
    rwa [mul_pow,Real.sq_sqrt (by positivity)] at h
  obtain ⟨i,hi⟩ := last_exists n
  have hl : i < 1600 := rosen_strict.lt_iff_lt.mp (by
    rw [Pack.Base1600.last_eq]
    exact hi.1.trans_lt (by omega))
  have hh := prefix_density i hl
  rw [agree Pack.Base1600.checked (i+1) hl] at hh
  have ht := Nat.mul_le_mul_left (1423^2) (show n+1 ≤ rosen (i+1) from hi.2)
  rw [last_count hi]
  by_cases hu : 13 ≤ n
  · have hm : 5 ≤ i := by
      by_contra! h
      have ha := rosen_strict.monotone (show i+1 ≤ 5 by omega)
      have hb : rosen 5 = 13 := (agree longer_valid 5 (by decide)).symm.trans (by decide)
      have := hi.2
      omega
    rw [ite_eq_left (show 5 ≤ i from hm)] at hh
    rw [ite_eq_left hu]
    have hr : 1423^2*((n:ℝ)+1) ≤ (1000*((i:ℝ)+1))^2 + 0 := by
      exact_mod_cast ht.trans hh
    push_cast
    linarith only [hr]
  · have he : (if 5 ≤ i then 0 else 3000000) ≤ 3000000 := by
      split <;> decide
    have hr : 1423^2*((n:ℝ)+1) ≤ (1000*((i:ℝ)+1))^2 + 3000000 := by
      exact_mod_cast ht.trans (hh.trans (Nat.add_le_add_left he _))
    rw [ite_eq_right hu]
    push_cast
    linarith only [hr]

theorem ceiling (n : ℕ) : (F n:ℝ)^2 ≤ 1.847^2*((n:ℝ)+1) := by
  by_cases h : 2 ≤ n
  · have hu := pow_le_pow_left₀ (by positivity) (Strong.upper n h) 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hu
    linarith only [hu,Nat.cast_nonneg (α:=ℝ) n]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
  · norm_num [F,at_origin]
  · have ha : F 1 = 2 := by simpa [Discrete.one_mark] using count_at_contact 1
    norm_num [ha]

def N (U : ℝ) (n : ℕ) : ℝ := (F n:ℝ)/U

theorem N_nn {U : ℝ} (hu : 0 < U) (t : ℕ) : 0 ≤ N U t := by unfold N; positivity

theorem N_mono {U : ℝ} (hu : 0 < U) : Monotone (N U) := by
  intro t u ht
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (F_mono ht)) hu.le

theorem N_mul {U : ℝ} (hu : 0 < U) (t : ℕ) : N U t*U = F t :=
  div_mul_cancel₀ _ hu.ne'

theorem N_hi {U : ℝ} (hu : 0 < U) (n : ℕ) :
    (N U n)^2*U^2 ≤ 1.847^2*((n:ℝ)+1) := by
  rw [← mul_pow,N_mul hu]
  exact ceiling _

theorem N_lo {U : ℝ} (hu : 0 < U) {n : ℕ} (h : 13 ≤ n) :
    1.423^2*((n:ℝ)+1) ≤ (N U n)^2*U^2 := by
  rw [← mul_pow,N_mul hu]
  simpa only [ite_eq_left h,add_zero] using density n

theorem N_local {U : ℝ} (hu : 0 < U) {l t : ℕ} (hl : l ≤ t) (ht : t ≤ 2*l) :
    (N U t-N U l)^2*U^2 ≤ 1.188^2*((t:ℝ)-l) := by
  have hb := Strong.local_bound l (t-l) (by omega)
  rw [Nat.add_sub_of_le hl] at hb
  have h := pow_le_pow_left₀ (sub_nonneg.mpr (show (F l:ℝ) ≤ F t from
    Nat.cast_le.mpr (F_mono hl)))
    (show (F t:ℝ)-F l ≤ 1.188*Real.sqrt (t-l:ℕ) by linarith only [hb]) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_sub hl] at h
  rw [← mul_pow,sub_mul,N_mul hu,N_mul hu]
  exact h

theorem normalized_hinge {U : ℝ} (hu : 0 < U) (j : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    (∑ i ∈ recent (rosen j), max 0 (k-N U (rosen j-rosen i))) ≤ U*(1.188*k)^2/4 := by
  apply le_of_mul_le_mul_right _ hu
  rw [sum_mul]
  have he (m : ℕ) : max 0 (k-N U m)*U = max 0 (k*U-(F m:ℝ)) := by
    rw [max_mul_of_nonneg _ _ hu.le,zero_mul,sub_mul,N_mul hu]
  simp only [he]
  linarith only [Strong.hinge_all j (k*U) (mul_nonneg hk hu.le)]

end
end Erdos954.Max.Band

namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

/-- Normalized counts at the three half-heights. -/
structure Frame (n y s : ℕ) (U x e a f : ℝ) : Prop where
  sum : n = y+s
  big : 29000 ≤ s
  mid : 3*s ≤ y
  pos : 0 < U
  us : U^2 = (s:ℝ)
  small : 1/U ≤ 0.006
  fine : 1/U ≤ 0.001*(x+0.3)
  xy : x^2*U^2 = y
  q : N U (y/2) = x+e
  p : N U (n/2) = x+e+a
  r : N U ((y-s)/2) = x+e-f
  feasible : Feasible x e a f

theorem half_ineq (y : ℕ) :
    2*((y/2:ℕ):ℝ) ≤ y ∧ (y:ℝ) ≤ 2*((y/2:ℕ):ℝ)+1 := by
  exact_mod_cast (show 2*(y/2) ≤ y ∧ y ≤ 2*(y/2)+1 by omega)

theorem half_inc {s t l : ℕ} {U : ℝ} (hu : 0 < U) (us : U^2 = s)
    (big : 29000 ≤ s) (h : l ≤ t) (ht : t ≤ 2*l) (hd : 2*(t-l) ≤ s+1) :
    N U t-N U l ≤ 0.841 ∧ N U (t-l) ≤ 1.3065 := by
  have hb : (29000:ℝ) ≤ s := by exact_mod_cast big
  have hd' : 2*((t-l:ℕ):ℝ) ≤ s+1 := by exact_mod_cast hd
  constructor
  · have hc := N_local hu h ht
    rw [Nat.cast_sub h] at hd'
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
    linarith only [hc,hd',hb,us]
  · apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
    linarith only [N_hi hu (t-l),hd',hb,us]

theorem normalized_middle {y s : ℕ} {U x e f : ℝ} (hu : 0 < U) (us : U^2 = s)
    (xy : x^2*U^2 = y) (small : 1/U ≤ 0.006) (fine : 1/U ≤ 0.001*(x+0.3))
    (big : 29000 ≤ s) (mid : 3*s ≤ y)
    (q : N U (y/2) = x+e) (r : N U ((y-s)/2) = x+e-f) :
    x^2 ≤ (x+e-f)^2+2.613*f+0.001*(x+0.3)*(x+e)+0.006^2 := by
  let t := y/2
  let l := (y-s)/2
  have h : l ≤ t := by unfold l t; omega
  have hv := (half_inc hu us big h (by unfold l t; omega) (by unfold l t; omega)).2
  have h₁ : (F t:ℝ) = (x+e)*U := by rw [← q]; exact (N_mul hu t).symm
  have h₂ : (F l:ℝ) = (x+e-f)*U := by rw [← r]; exact (N_mul hu l).symm
  have h₃ : (F (t-l):ℝ) ≤ 1.3065*U := (div_le_iff₀ hu).mp hv
  have h₄ : (F l:ℝ) ≤ F t := Nat.cast_le.mpr (F_mono h)
  have hc := midpoint_constraint h
  have hu' := (div_le_iff₀ hu).mp small
  have hs : (F t:ℝ) ≤ (F t:ℝ)*(0.001*(x+0.3)*U) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).mp fine) (Nat.cast_nonneg (α:=ℝ) (F t))
  have hh := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₄)
  rw [h₂,h₁] at hc hh
  rw [h₁] at hs
  have hd : (y:ℝ) ≤ 2*(t:ℝ)+1 := (half_ineq y).2
  have hl : (F l:ℝ) ≤ (x+e)*U := h₄.trans_eq h₁
  rw [h₂] at hl
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
  linarith only [xy,hd,hc,hh,hl,hs,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hu' 2]

theorem makeFrame {n y s : ℕ} (hn : 1012028 < n) (hs : n = y+s)
    (lo : 3*y < 100*s) (hi : 100*s < 32*y) :
    ∃ U x e a f, Frame n y s U x e a f := by
  have big : 29000 ≤ s := by omega
  have mid : 3*s ≤ y := by omega
  have hb : (29000:ℝ) ≤ s := by exact_mod_cast big
  let U := Real.sqrt s
  have hu : 0 < U := Real.sqrt_pos.mpr (by linarith only [hb])
  have us : U^2 = (s:ℝ) := Real.sq_sqrt (by positivity)
  have hU := sq_pos_of_pos hu
  have small : 1/U ≤ 0.006 := by
    rw [div_le_iff₀ hu]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hb,us]
  let x := Real.sqrt y / U
  have x0 : 0 ≤ x := by unfold x; positivity
  have xy : x^2*U^2 = y := by
    rw [← mul_pow,show x*U = Real.sqrt y from div_mul_cancel₀ _ hu.ne',Real.sq_sqrt (by positivity)]
  have xl : 1.76 ≤ x := by
    apply le_of_sq_le_sq _ x0
    apply le_of_mul_le_mul_right _ hU
    have hh : 100*(s:ℝ) < 32*(y:ℝ) := by exact_mod_cast hi
    linarith only [hh,hb,us,xy]
  have xu : x ≤ 5.8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_right _ hU
    have hh : 3*(y:ℝ) < 100*(s:ℝ) := by exact_mod_cast lo
    linarith only [hh,hb,us,xy]
  have fine : 1/U ≤ 0.001*(x+0.3) := by
    rw [div_le_iff₀ hu]
    apply le_of_sq_le_sq _ (by positivity)
    have hn' : 1000000 ≤ (y:ℝ)+s := by exact_mod_cast (show 1000000 ≤ y+s by omega)
    linarith only [hn',xy,us,mul_le_mul_of_nonneg_right xl hU.le,hU]
  let e := N U (y/2)-x
  let a := N U (n/2)-N U (y/2)
  let f := N U (y/2)-N U ((y-s)/2)
  have q : N U (y/2) = x+e := by unfold e; ring
  have p : N U (n/2) = x+e+a := by unfold e a; ring
  have r : N U ((y-s)/2) = x+e-f := by unfold e f; ring
  refine ⟨U,x,e,a,f,hs,big,mid,hu,us,small,fine,xy,q,p,r,
    xl,xu,?_,?_,sub_nonneg.mpr (N_mono hu (by omega)),?_,
    sub_nonneg.mpr (N_mono hu (by omega)),?_,?_,?_,
    normalized_middle hu us xy small fine big mid q r⟩
  · apply sub_nonneg.mpr
    apply le_of_sq_le_sq _ (N_nn hu _)
    apply le_of_mul_le_mul_right _ hU
    linarith only [xy,(half_ineq y).2,N_lo hu (show 13 ≤ y/2 by omega),
      Nat.cast_nonneg (α:=ℝ) (y/2)]
  · apply sub_le_iff_le_add.mpr
    have hh : N U (y/2) ≤ 1.31*x := by
      apply le_of_sq_le_sq _ (by positivity)
      apply le_of_mul_le_mul_right _ hU
      have hy : (29000:ℝ) ≤ y := by exact_mod_cast (show 29000 ≤ y by omega)
      linarith only [xy,hy,(half_ineq y).1,N_hi hu (y/2)]
    linarith only [hh,xu]
  · exact (half_inc hu us big (show y/2 ≤ n/2 by omega) (by omega) (by omega)).1
  · exact (half_inc hu us big (show (y-s)/2 ≤ y/2 by omega) (by omega) (by omega)).1
  · rw [← p]
    apply le_of_mul_le_mul_right _ hU
    have he : (n:ℝ) = (y:ℝ)+s := by exact_mod_cast hs
    linarith only [xy,us,he,(half_ineq n).2,N_lo hu (show 13 ≤ n/2 by omega)]
  · rw [← r]
    apply le_of_mul_le_mul_right _ hU
    have he : ((y-s:ℕ):ℝ) = (y:ℝ)-s := Nat.cast_sub (by omega)
    linarith only [xy,us,he,(half_ineq (y-s)).2,N_lo hu (show 13 ≤ (y-s)/2 by omega)]

end
end Erdos954.Max.Band
