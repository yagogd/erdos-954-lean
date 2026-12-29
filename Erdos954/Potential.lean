module

public import Erdos954.Prefix

@[expose] public section

set_option autoImplicit false

/-! Lower bound for the discrete Abel potential. Split the marks at a
contact near 0.69(n+1) and at half that contact. The three resulting
estimates close the induction in induction_paid. -/

namespace Erdos954.Max.Discrete
set_option maxHeartbeats 2700000

theorem on_ramp (z : ℝ) (ha : 0 ≤ z) (hb : z ≤ 5/7) :
    0 ≤ 1 - (1+z^2)*(1.0885 - 0.385*z - 0.0885*(1-1.4*z)^3)^2 := by
  have hl : 0 ≤ z-0 := sub_nonneg.mpr ha
  have hr : 0 ≤ 5/7-z := sub_nonneg.mpr hb
  have he : 1 - (1+z^2)*(1.0885 - 0.385*z - 0.0885*(1-1.4*z)^3)^2 =
      0 + (109531219/390625000) * (z-0)^1 * (5/7-z)^7 +
      (3544330362839/1562500000000) * (z-0)^2 * (5/7-z)^6 +
      (1011386452307/195312500000) * (z-0)^3 * (5/7-z)^5 +
      (1456859684847/312500000000) * (z-0)^4 * (5/7-z)^4 +
      (680102868571/390625000000) * (z-0)^5 * (5/7-z)^3 +
      (411893502013/1562500000000) * (z-0)^6 * (5/7-z)^2 +
      (48135029509/781250000000) * (z-0)^7 * (5/7-z)^1 +
      (6615050323/781250000000) * (z-0)^8 * (5/7-z)^0 := by ring
  rw [he]
  positivity

theorem after_ramp (z : ℝ) (ha : 5/7 ≤ z) (hb : z ≤ 311/110) :
    0 ≤ 1 - (1+z^2)*(1.0885 - 0.385*z)^2 := by
  have hl : 0 ≤ z-5/7 := sub_nonneg.mpr ha
  have hr : 0 ≤ 311/110-z := sub_nonneg.mpr hb
  have he : 1 - (1+z^2)*(1.0885 - 0.385*z)^2 =
      0 + (40337755843/1401458388528200) * (z-5/7)^0 * (311/110-z)^4 +
      (99069030599/560583355411280) * (z-5/7)^1 * (311/110-z)^3 +
      (678882236212411/280291677705640000) * (z-5/7)^2 * (311/110-z)^2 +
      (1406121640000/7007291942641) * (z-5/7)^3 * (311/110-z)^1 +
      (351530410000/7007291942641) * (z-5/7)^4 * (311/110-z)^0 := by ring
  rw [he]
  positivity

theorem close_left (z : ℝ) (ha : 139/250 ≤ z) (hb : z ≤ 639/1000) :
    0 < 2*0.2723*(1.0885*z*(1.423) - 0.2723*(1-z^2) + (2*(1.423-(1.423))-1.773)*z^2) - ((1.0885-1.119*z)*z)^2 := by
  have hl : 0 ≤ z-139/250 := sub_nonneg.mpr ha
  have hr : 0 ≤ 639/1000-z := sub_nonneg.mpr hb
  have he : 2*0.2723*(1.0885*z*(1.423) - 0.2723*(1-z^2) + (2*(1.423-(1.423))-1.773)*z^2) - ((1.0885-1.119*z)*z)^2 =
      1/1000000 + (13121032124846/741536265625) * (z-139/250)^0 * (639/1000-z)^4 +
      (145276693341067/1483072531250) * (z-139/250)^1 * (639/1000-z)^3 +
      (444254297536519/2966145062500) * (z-139/250)^2 * (639/1000-z)^2 +
      (428644054256423/5932290125000) * (z-139/250)^3 * (639/1000-z)^1 +
      (70766345709399/47458321000000) * (z-139/250)^4 * (639/1000-z)^0 := by ring
  rw [he]
  positivity

theorem close_right (z : ℝ) (ha : 639/1000 ≤ z) (hb : z ≤ 1) :
    0 < 2*0.2723*(1.0885*z*(1.423 - 1.5*(z-0.639)) - 0.2723*(1-z^2) + (2*(1.423-(1.423 - 1.5*(z-0.639)))-1.773)*z^2) - ((1.0885-1.119*z)*z)^2 := by
  have hl : 0 ≤ z-639/1000 := sub_nonneg.mpr ha
  have hr : 0 ≤ 1-z := sub_nonneg.mpr hb
  have he : 2*0.2723*(1.0885*z*(1.423 - 1.5*(z-0.639)) - 0.2723*(1-z^2) + (2*(1.423-(1.423 - 1.5*(z-0.639)))-1.773)*z^2) - ((1.0885-1.119*z)*z)^2 =
      1/1000000 + (3724544511021/893871739000000) * (z-639/1000)^0 * (1-z)^4 +
      (1174167335509/893871739000) * (z-639/1000)^1 * (1-z)^3 +
      (897993509107/89387173900) * (z-639/1000)^2 * (1-z)^2 +
      (332096739613/17877434780) * (z-639/1000)^3 * (1-z)^1 +
      (7676073350/893871739) * (z-639/1000)^4 * (1-z)^0 := by ring
  rw [he]
  positivity

end Erdos954.Max.Discrete

namespace Erdos954.Max.Discrete
open Finset
noncomputable section
set_option maxHeartbeats 1300000

def ramp (x : ℝ) : ℝ := (max (1-x) 0)^3

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by unfold ramp; positivity

theorem ramp_anti : Antitone ramp := by
  intro x y le
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _

/-- A cubic majorizes the loss. Two rational polynomial identities suffice. -/
theorem compensation (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h : 1 ≤ a^2*(1+x^2)) :
    1.0885 ≤ a + 0.385*x + 0.0885*ramp (1.4*x) := by
  by_cases high : 2177/770 ≤ x
  · linarith only [high,ha,ramp_nonneg (1.4*x)]
  have hs : (1+x^2)*(1.0885-0.385*x-0.0885*ramp (1.4*x))^2 ≤ 1 := by
    unfold ramp
    rcases le_total x (5/7) with b|b
    · rw [max_eq_left (by linarith : 0 ≤ 1-1.4*x)]
      linarith only [on_ramp x hx b]
    · rw [max_eq_right (by linarith : 1-1.4*x ≤ 0)]
      linarith only [after_ramp x b (by linarith)]
  have hv : (1.0885-0.385*x-0.0885*ramp (1.4*x))^2 ≤ a^2 :=
    le_of_mul_le_mul_left ((hs.trans h).trans_eq (mul_comm _ _)) (by positivity)
  linarith only [le_of_sq_le_sq hv ha]

theorem ramp_step {u d : ℝ} (hd : 0 ≤ d) :
    4*d*ramp (u+d) ≤ (max (1-u) 0)^4 - (max (1-(u+d)) 0)^4 := by
  unfold ramp
  rcases le_total (1-(u+d)) 0 with h|h
  · rw [max_eq_right h]
    nlinarith only [show 0 ≤ (max (1-u) 0)^4 by positivity]
  rw [max_eq_left h,max_eq_left (by linarith : 0 ≤ 1-u)]
  have hx : 0 ≤ d^2 * (6*(1-(u+d))^2 + 4*(1-(u+d))*d + d^2) := by positivity
  linarith only [hx]

theorem ramp_range {d : ℝ} (hd : 0 < d) (k : ℕ) :
    4*d * ∑ i ∈ range (k+1), ramp (d*i) ≤ 4*d+1 := by
  let G := fun j : ℕ => (max (1-d*j) 0)^4
  have hh : ∑ i ∈ range k, 4*d*ramp (d*((i+1:ℕ):ℝ)) ≤
      ∑ i ∈ range k, (G i - G (i+1)) := by
    apply sum_le_sum
    intro i _
    unfold G
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact ramp_step hd.le
  rw [← mul_sum,sum_range_sub'] at hh
  have hg : G 0 = 1 := by norm_num [G]
  have hl : 0 ≤ G k := by unfold G; positivity
  rw [sum_range_succ',show ramp (d*↑(0:ℕ)) = 1 by norm_num [ramp]]
  linarith only [hh,hg,hl]

theorem ramp_total (k : ℕ) {Z : ℝ} (hz : 500 ≤ Z) :
    0.0885 * Z * (∑ i ∈ recent (rosen k),
      ramp ((20/(17*Z))*((k-i:ℕ):ℝ))) ≤ 0.019*Z^2 := by
  have hp : 0 < Z := by linarith
  let d := 20/(17*Z)
  let t := fun i : ℕ => k - i
  have hi : ∀ i ∈ recent (rosen k), i ≤ k :=
    fun _ h => rosen_strict.le_iff_le.mp (mem_recent.mp h).2
  have inj : Set.InjOn t (↑(recent (rosen k)) : Set ℕ) := by
    intro i h j g e
    unfold t at e
    have := hi i h
    have := hi j g
    omega
  have sub : (recent (rosen k)).image t ⊆ range (k+1) := by
    intro v h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [mem_range]; unfold t; omega
  have hv : (∑ i ∈ recent (rosen k), ramp (d * t i)) ≤
      ∑ i ∈ range (k+1), ramp (d*i) := by
    rw [← sum_image (f:=fun i : ℕ => ramp (d*i)) inj]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ramp_nonneg _)
  have pd : 0 < d := by unfold d; positivity
  have hh := (mul_le_mul_of_nonneg_left hv (show 0 ≤ 4*d by positivity)).trans (ramp_range pd k)
  have hx : (∑ i ∈ recent (rosen k), ramp (d * t i)) ≤ 1 + 17*Z/80 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*d by positivity)
    apply hh.trans
    unfold d
    exact le_of_eq (by field_simp; ring)
  have hc := mul_le_mul_of_nonneg_left hx (show 0 ≤ 0.0885*Z by positivity)
  change 0.0885*Z*(∑ i ∈ recent (rosen k), ramp (d * t i)) ≤ _
  nlinarith only [hc,mul_le_mul_of_nonneg_left hz hp.le,hp]

end
end Erdos954.Max.Discrete

namespace Erdos954.Max.Discrete
open Finset
noncomputable section
set_option maxHeartbeats 1300000

def mass (n : ℕ) (E : Finset ℕ) := ∑ i ∈ E, phi (n-rosen i)

theorem one_mark : rosen 1 = 1 := by simp [rosen,rosenAux]

theorem mark_bound {n i : ℕ} (h : Paid n) (hi : rosen i ≤ n) (ht : 2 ≤ i) :
    ((i:ℝ)+1)^2 ≤ 1.84827^2*(rosen i:ℝ) := by
  have hh : 2 ≤ rosen i := ht.trans (rosen_strict.id_le i)
  have he := upper_exact _ hh (paid_down h hi)
  rw [count_at_contact, Nat.cast_add, Nat.cast_one] at he
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hs
  linarith only [hs]

theorem mark_all {n i : ℕ} (h : Paid n) (hi : rosen i ≤ n) :
    ((i:ℝ)+1)^2 ≤ 1.84827^2*(rosen i:ℝ)+1 := by
  by_cases ht : 2 ≤ i
  · linarith only [mark_bound h hi ht]
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl|rfl <;> norm_num [one_mark,rosen_zero]

theorem sum_marks {n P : ℕ} (h : Paid n) (hP : 2 ≤ P)
    (hi : ∀ i < P, rosen i ≤ n) :
    (P:ℝ)^3 ≤ 10.251 * ∑ i ∈ range P, (rosen i:ℝ) := by
  induction P, hP using Nat.le_induction with
  | base => norm_num [sum_range_succ, one_mark,rosen_zero]
  | succ k hk ih =>
    have hh := mark_bound h (hi k (by omega)) hk
    have old := ih fun i lt => hi _ (by omega)
    rw [sum_range_succ,Nat.cast_succ]
    nlinarith only [old,hh,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) (rosen k)]

theorem phi_support {n a : ℕ} {S : ℝ} (hs : 0 < S) (he : S^2 = (n:ℝ)+1) (ha : a ≤ n) :
    (3*1.04-1.04^3)*S^2 + 1.04^3*a ≤ 2*S^3*phi (n-a) := by
  let u := Real.sqrt (((n-a:ℕ):ℝ)+1)
  have hp : 0 < u := by unfold u; positivity
  have hu : u^2 = S^2-a := by
    unfold u
    rw [Real.sq_sqrt (by positivity),Nat.cast_sub ha,he]; ring
  have hc : 0 ≤ (1.04*u-S)^2 * (1.04*u+2*S) := by positivity
  have hφ : 1 ≤ phi (n-a)*u := phi_floor _
  apply le_of_mul_le_mul_right _ hp
  linarith only [hc,congrArg (fun z => z*u) hu,
    mul_le_mul_of_nonneg_left hφ (show 0 ≤ S^3 by positivity)]

theorem early_mass {n y : ℕ} {S : ℝ} (hs : 0 < S) (he : S^2 = (n:ℝ)+1)
    (h : Paid n) (hy : y ≤ n) (hp : 2 ≤ F y) :
    1.119*F y-0.07*S ≤ S*mass n (indices y) := by
  have hm := sum_marks h hp (fun _ hi => (rank_iff.mp hi).trans hy)
  have hd : (∑ i ∈ range (F y), ((3*1.04-1.04^3)*S^2 + 1.04^3*rosen i : ℝ)) ≤
      ∑ i ∈ range (F y), 2*S^3*phi (n-rosen i) := by
    apply sum_le_sum
    intro i hi
    exact phi_support hs he ((rank_iff.mp (mem_range.mp hi)).trans hy)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_sum] at hd
  unfold mass
  rw [initial_segment]
  have hc : 0 ≤ ((F y:ℝ)-0.86*S)^2 * (F y+2*0.86*S : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [hm,hd,hc,show 0 ≤ S^3 by positivity,show 0 ≤ (F y:ℝ)*S^2 by positivity]

theorem count_lower (n : ℕ) : 1.414 * Real.sqrt n ≤ (F n:ℝ) + 1/2 := by
  have ht := (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (covers n))).trans (full_triangle n)
  have h : 2*((n:ℝ)+1) ≤ (F n:ℝ)*(F n+1 : ℝ) := by exact_mod_cast ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) n]

end
end Erdos954.Max.Discrete

namespace Erdos954.Max.Discrete
open Finset
noncomputable section
set_option maxHeartbeats 1300000

theorem suffix_gap {k i : ℕ} (h : Paid (rosen k)) (hi : i ∈ recent (rosen k)) :
    ((k-i:ℕ):ℝ) ≤ 1.19 * Real.sqrt (rosen k-rosen i : ℕ) := by
  obtain ⟨hl,hu⟩ := mem_recent.mp hi
  have ht := Nat.add_sub_of_le hu
  have hp := local_exact (rosen i) (rosen k-rosen i) (by omega) (by rwa [ht])
  rw [ht, count_at_contact,count_at_contact,Nat.cast_succ,Nat.cast_succ] at hp
  rw [Nat.cast_sub (rosen_strict.le_iff_le.mp hu)]
  linarith only [hp]

theorem late_item {n k i : ℕ} {Z : ℝ} (hz : 0 < Z)
    (he : Z^2+(rosen k:ℝ) = (n:ℝ)+1) (hy : rosen k ≤ n)
    (h : Paid (rosen k)) (hi : i ∈ recent (rosen k)) :
    1.0885*Z ≤ Z^2*phi (n-rosen i) + 0.2723*((F (rosen k-rosen i):ℝ)+1/2)
      + 0.0885*Z*ramp (20/(17*Z)*((k-i:ℕ):ℝ)) := by
  let d := rosen k-rosen i
  let u := Real.sqrt (d:ℝ)
  let a := phi (n-rosen i)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have ha : 0 ≤ a := by unfold a; rw [rationalize]; positivity
  have hle := (mem_recent.mp hi).2
  have hd : Z^2+u^2 = ((n-rosen i:ℕ):ℝ)+1 := by
    unfold u d
    rw [Real.sq_sqrt (by positivity),Nat.cast_sub hle,Nat.cast_sub (hle.trans hy)]
    linarith
  have hφ : 1 ≤ (Z*a)^2*(1+(u/Z)^2) := by
    have hh := pow_le_pow_left₀ (by norm_num) (phi_floor (n-rosen i)) 2
    rw [one_pow,mul_pow,Real.sq_sqrt (by positivity),← hd] at hh
    refine hh.trans_eq ?_
    change a^2*(Z^2+u^2) = _
    field_simp
  have hc := compensation (u/Z) (Z*a) (by positivity) (by positivity) hφ
  have sep : ((k-i:ℕ):ℝ) ≤ 1.19*u := suffix_gap h hi
  have hg : 20/(17*Z)*((k-i:ℕ):ℝ) ≤ 1.4*(u/Z) := by
    field_simp
    linarith only [sep]
  have hr := mul_le_mul_of_nonneg_left (ramp_anti hg) hz.le
  have hl : 1.414*u ≤ (F (rosen k-rosen i):ℝ)+1/2 := count_lower d
  have eq : Z*(u/Z) = u := by field_simp
  change _ ≤ Z^2*a + _ + _
  linarith only [mul_le_mul_of_nonneg_left hc hz.le,hr,hl,eq,hu]

/-- The diagonal of the small triangle covers the half-unit in the
lower count once the contact is large. -/
theorem cost_half {k : ℕ} (h : Paid (rosen k)) (hy : 1000 ≤ rosen k) :
    (cost (rosen k) (recent (rosen k)):ℝ) + ((recent (rosen k)).card:ℝ)/2 ≤
      (rosen k:ℝ) - (F (rosen k/2):ℝ)^2/2 := by
  let y := rosen k
  have ht : 2*((y:ℝ)+1) =
      (F (y/2):ℝ)*(F (y/2)+1 : ℝ) + 2*(cost y (recent y):ℝ) := by
    have h₀ := half_split (rosen k)
    rw [pin] at h₀
    exact_mod_cast h₀
  have hK := upper_exact y (by unfold y; omega) h
  have hP := count_lower (y/2)
  have yb : (1000:ℝ) ≤ y := by exact_mod_cast hy
  have hb : (y:ℝ) ≤ 2*((y/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show y ≤ 2*(y/2)+1 by omega)
  have hs : 0.7*Real.sqrt y ≤ Real.sqrt (y/2:ℕ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [hb,yb]
  have hs' : 30 ≤ Real.sqrt (y:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hr : ((recent y).card:ℝ) + F (y/2) = F y := by exact_mod_cast card_recent y
  change (cost y (recent y):ℝ) + ((recent y).card:ℝ)/2 ≤ (y:ℝ) - (F (y/2):ℝ)^2/2
  linarith only [ht,hK,hP,hs,hs',hr]

theorem late_mass {n k : ℕ} {Z : ℝ} (hz : 500 ≤ Z)
    (he : Z^2+(rosen k:ℝ) = (n:ℝ)+1) (hy : rosen k ≤ n)
    (h : Paid (rosen k)) (hl : 1000 ≤ rosen k) :
    1.0885*Z*((F (rosen k):ℝ)-F (rosen k/2)) -
      0.2723*((rosen k:ℝ) - (F (rosen k/2):ℝ)^2/2) - 0.019*Z^2 ≤
      Z^2 * mass n (recent (rosen k)) := by
  let E := recent (rosen k)
  have hh : ∑ _i ∈ E, 1.0885*Z ≤
      ∑ i ∈ E, (Z^2*phi (n-rosen i) + 0.2723*((F (rosen k-rosen i):ℝ)+1/2)
      + 0.0885*Z*ramp (20/(17*Z)*((k-i:ℕ):ℝ))) :=
    sum_le_sum (fun _ hi => late_item (by linarith : 0 < Z) he hy h hi)
  have hr : ((recent (rosen k)).card:ℝ)+F (rosen k/2) = F (rosen k) :=
    by exact_mod_cast card_recent (rosen k)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum] at hh
  have hc := cost_half h hl
  unfold cost at hc
  unfold E at hh
  unfold mass
  linarith only [hh,hc,ramp_total k hz,congrArg (fun x => Z*x) hr]

end
end Erdos954.Max.Discrete

namespace Erdos954.Max.Discrete
open Finset
noncomputable section
set_option maxHeartbeats 900000

def length (n j : ℕ) := min (j+1) (F (n-rosen j))

theorem total_length (n : ℕ) : solutionCount n+1 = ∑ j ∈ indices n, length n j := by
  let V := fun j => (range (length n j)) ×ˢ ({j} : Finset ℕ)
  have he : insert (0,0) (pairs n) = (indices n).biUnion V := by
    ext ⟨i,j⟩
    simp only [mem_insert,Prod.mk.injEq,mem_pairs,mem_biUnion,mem_indices,V,
      mem_product,mem_singleton,mem_range,length,lt_min_iff,rank_iff]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨h1,h2,h3⟩)
      · exact ⟨0,by simp [rosen_zero]⟩
      · exact ⟨j,by omega⟩
    · rintro ⟨a,ha,⟨hi,hj⟩,rfl⟩
      omega
  have hd : (↑(indices n) : Set ℕ).PairwiseDisjoint V := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ a b => h
      ((mem_singleton.mp (mem_product.mp a).2).symm.trans (mem_singleton.mp (mem_product.mp b).2))
  have ho : (0,0) ∉ pairs n := by simp [mem_pairs]
  have hc := congrArg Finset.card he
  rw [card_insert_of_notMem ho,card_pairs,card_biUnion hd] at hc
  simpa only [V,card_product,card_range,card_singleton,mul_one] using hc

theorem total_real {n l : ℕ} (h : l ≤ n) :
    (solutionCount n:ℝ)+1 = (∑ j ∈ range (F l), (length n j:ℝ)) +
      ∑ j ∈ indices n \ indices l, (length n j:ℝ) := by
  have h₀ := total_length n
  have hh : (solutionCount n:ℝ)+1 = ∑ j ∈ indices n, (length n j:ℝ) := by
    exact_mod_cast h₀
  rw [hh,← initial_segment, add_comm, sum_sdiff (indices_mono h)]

theorem pair_slant {n i j : ℕ} {S : ℝ} (h : Paid n) (hs : 1000 ≤ S)
    (he : S^2 = (n:ℝ)+1) (hp : rosen i+rosen j ≤ n) :
    ((i:ℝ)+1)+((j:ℝ)+1) ≤ 2.614*S := by
  have hr : (rosen i:ℝ)+rosen j ≤ n := by exact_mod_cast hp
  have n0 : 0 ≤ (n:ℝ) := by positivity
  apply le_of_sq_le_sq _ (by have : 0 < S := by linarith
                             positivity)
  nlinarith only [mark_all h (show rosen i ≤ n by omega),mark_all h (show rosen j ≤ n by omega),
    hr,he,sq_nonneg ((i:ℝ)-j),hs]

theorem length_slant {n j : ℕ} {S : ℝ} (h : Paid n) (hs : 1000 ≤ S)
    (he : S^2 = (n:ℝ)+1) (hj : rosen j ≤ n) :
    (length n j:ℝ) ≤ 2.614*S-((j:ℝ)+1) := by
  let d := n-rosen j
  obtain ⟨i,hi⟩ := last_exists d
  have hf : length n j ≤ i+1 := (min_le_right _ _).trans_eq (last_count hi)
  have hc : (length n j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hf
  have h₁ : rosen i ≤ n-rosen j := hi.1
  linarith only [hc,pair_slant h hs he (show rosen i + rosen j ≤ n by omega)]

theorem length_tri (n j : ℕ) : (length n j:ℝ) ≤ (j:ℝ)+1 := by
  exact_mod_cast (show length n j ≤ j+1 from min_le_left _ _)

theorem sum_rank (k : ℕ) :
    (∑ i ∈ range k, ((i:ℝ)+1)) = k*(k+1:ℝ)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

/-- Last L rows cut off an explicit triangular corner, without integration. -/
theorem corner {n l : ℕ} {S : ℝ} (h : Paid n) (hs : 1000 ≤ S)
    (he : S^2 = (n:ℝ)+1) (hl : l ≤ n) (L : ℕ) (hL : L ≤ F l) :
    (∑ i ∈ range (F l), (length n i:ℝ)) ≤
      F l*(F l+1:ℝ)/2 - L*(2*(F l:ℝ)-2.614*S-L) := by
  let j := F l-L
  have hj : j+L = F l := Nat.sub_add_cancel hL
  have hj' : (j:ℝ)+L = F l := by exact_mod_cast hj
  have first : (∑ i ∈ range j, (length n i:ℝ)) ≤ j*(j+1:ℝ)/2 := by
    rw [← sum_rank]; exact sum_le_sum (fun i _ => length_tri n i)
  have final : (∑ i ∈ range L, (length n (j+i):ℝ)) ≤
      ∑ i ∈ range L, (2.614*S-(j:ℝ)-((i:ℝ)+1)) := by
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have hl' : rosen (j+i) ≤ l := rank_iff.mp (by omega)
    have hh := length_slant h hs he (hl'.trans hl)
    rw [Nat.cast_add] at hh
    linarith
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_rank] at final
  rw [← hj,sum_range_add,Nat.cast_add]
  linarith only [first,final]

end
end Erdos954.Max.Discrete

namespace Erdos954.Max.Discrete
open Finset
noncomputable section
set_option maxHeartbeats 1100000

def cut (n : ℕ) := 69*(n+1)/100

theorem cut_le (n : ℕ) : cut n ≤ n := by unfold cut; omega

theorem count_cut {n : ℕ} {S : ℝ} (hs : 1000 ≤ S) (he : S^2 = (n:ℝ)+1) :
    1.1*S ≤ (F (cut n):ℝ) := by
  have hc : 69*((n:ℝ)+1) ≤ 100*(cut n:ℝ)+100 := by
    exact_mod_cast (show 69*(n+1) ≤ 100*cut n+100 by unfold cut; omega)
  have ht : 0.8*S ≤ Real.sqrt (cut n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [hs,hc,he]
  linarith only [hs,ht,count_lower (cut n)]

theorem cone_bound {n : ℕ} {S : ℝ} (h : Paid n) (hs : 1000 ≤ S)
    (he : S^2 = (n:ℝ)+1) (hk : (F (cut n):ℝ) ≤ 1.423*S) :
    (∑ i ∈ range (F (cut n)), (length n i:ℝ)) ≤
    S^2 - 1.146*S*(1.423*S-F (cut n)) := by
  let K : ℝ := F (cut n)
  have hp : 0 < S := by linarith
  have hl : 1.1*S ≤ K := count_cut hs he
  have hb : K ≤ 1.423*S := hk
  have hh : S ≤ S^2/1000 := by nlinarith only [mul_le_mul_of_nonneg_left hs hp.le]
  by_cases small : K ≤ 1.36*S
  · have hc := corner h (by linarith : 1000 ≤ S) he (cut_le n) 0 (Nat.zero_le _)
    rw [Nat.cast_zero,zero_mul,sub_zero] at hc
    apply hc.trans
    change K*(K+1)/2 ≤ S^2-1.146*S*(1.423*S-K)
    linarith only [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hl),hh,small,hp,mul_le_mul_of_nonneg_left small hp.le,
      mul_le_mul_of_nonneg_left hl hp.le]
  let L := ⌊0.115*S⌋₊
  have u : (L:ℝ) ≤ 0.115*S := Nat.floor_le (by positivity)
  have v : 0.115*S < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : (L:ℝ) ≤ K := by linarith
  have hL : L ≤ F (cut n) := Nat.cast_le.mp hx
  have hc := corner h (by linarith : 1000 ≤ S) he (cut_le n) L hL
  have hd : 0 ≤ 2*K-2.614*S := by linarith
  have ha := mul_le_mul_of_nonneg_right (show 0.115*S-1 ≤ (L:ℝ) by linarith) hd
  have hm := pow_le_pow_left₀ (by positivity) u 2
  apply hc.trans
  change K*(K+1)/2 - L*(2*K-2.614*S-L) ≤ S^2 - 1.146*S*(1.423*S-K)
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (le_of_not_ge small)),
    ha,hm,hh,hb,hp,mul_le_mul_of_nonneg_left hb hp.le,
    mul_le_mul_of_nonneg_left (le_of_not_ge small) hp.le]

theorem phi_pos (n : ℕ) : 0 < phi n := by rw [rationalize]; positivity

theorem upper_succ {n d : ℕ} (h : Paid n) (hd : d ≤ n) :
    (F d:ℝ) ≤ 1.84827 * Real.sqrt ((d:ℝ)+1) := by
  by_cases ht : 2 ≤ d
  · have hs : Real.sqrt (d:ℝ) ≤ Real.sqrt ((d:ℝ)+1) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith only [upper_exact d ht (paid_down h hd),hs]
  have low : 1.4 ≤ Real.sqrt ((1:ℝ)+1) := Real.le_sqrt_of_sq_le (by norm_num)
  have hf : F 1 = 2 := by simpa [one_mark] using count_at_contact 1
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
  · norm_num [F,at_origin]
  · rw [hf,Nat.cast_one]; norm_num; linarith

theorem post_row {n j : ℕ} {S : ℝ} (h : Paid n) (he : S^2 = (n:ℝ)+1)
    (hj : j ∈ indices n \ indices (cut n)) :
    (length n j:ℝ) ≤ 0.573*S^2*phi (n-rosen j) := by
  obtain ⟨hl,hu⟩ := mem_sdiff.mp hj
  rw [mem_indices] at hl hu
  let d := n-rosen j
  have ht : 100*(d+1) ≤ 31*(n+1) := by unfold d; unfold cut at hu; omega
  have h' : 100*((d:ℝ)+1) ≤ 31*((n:ℝ)+1) := by exact_mod_cast ht
  have hk : (length n j:ℝ) ≤ (F d:ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  have hx := upper_succ h (show d ≤ n by unfold d; omega)
  let a := Real.sqrt ((d:ℝ)+1)
  have hp : 0 < a := by unfold a; positivity
  have hw : 1 ≤ phi d*a := phi_floor _
  have ha : a^2 = (d:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hv : 1.84827*a^2 ≤ 0.573*S^2 := by linarith only [h',ha,he,sq_nonneg S]
  apply le_of_mul_le_mul_right _ hp
  change (length n j:ℝ)*a ≤ 0.573*S^2*phi d*a
  have hq : (length n j:ℝ) ≤ 1.84827*a := hk.trans hx
  linarith only [hv,mul_le_mul_of_nonneg_right hq hp.le,
    mul_le_mul_of_nonneg_left hw (sq_nonneg S)]

theorem mass_nn (n : ℕ) (E : Finset ℕ) : 0 ≤ mass n E :=
  sum_nonneg (fun _ _ => (phi_pos _).le)

theorem post_mass {n : ℕ} {S : ℝ} (h : Paid n) (hs : 1000 ≤ S)
    (he : S^2 = (n:ℝ)+1) :
    2*(1.423*S-F (cut n)) ≤ S*mass n (indices n \ indices (cut n)) := by
  have hp : 0 < S := by linarith
  by_cases hk : (F (cut n):ℝ) ≤ 1.423*S
  · have hc := cone_bound h hs he hk
    have hh : (∑ j ∈ indices n \ indices (cut n), (length n j:ℝ)) ≤
        ∑ j ∈ indices n \ indices (cut n), 0.573*S^2*phi (n-rosen j) :=
      sum_le_sum (fun _ hj => post_row h he hj)
    rw [← mul_sum] at hh
    have hr : (n:ℝ) ≤ solutionCount n := Nat.cast_le.mpr (covers n)
    unfold mass
    apply le_of_mul_le_mul_left _ hp
    linarith only [hr,he,hc,hh,total_real (cut_le n)]
  · exact (show 2*(1.423*S-F (cut n)) ≤ 0 by linarith).trans (mul_nonneg hp.le (mass_nn _ _))

end
end Erdos954.Max.Discrete

namespace Erdos954.Max.Discrete
set_option maxHeartbeats 1700000

theorem scalar_close (p r z A B C : ℝ)
    (hz : 0.556 ≤ z) (hu : z ≤ 1) (hr : r + 1.5*z ≤ 2.3815)
    (ha : 1.119*p-0.07 ≤ A)
    (hb : 1.0885*z*(r-p)-0.2723*(1-z^2-p^2/2)-0.019*z^2 ≤ z^2*B)
    (hc : 2*(1.423-r) ≤ C) (hn : 0 ≤ C) :
    1.684 < A+B+C := by
  have hp : 0 < z := by linarith
  have hchoice : ∃ t : ℝ,
      0 < 2*0.2723*(1.0885*z*t-0.2723*(1-z^2)+(2*(1.423-t)-1.773)*z^2)
        - ((1.0885-1.119*z)*z)^2 ∧
      1.0885*z*t + 2*(1.423-t)*z^2 ≤ 1.0885*z*r + C*z^2 := by
    have inc : ∀ t : ℝ, r ≤ t →
        1.0885*z*t + 2*(1.423-t)*z^2 ≤ 1.0885*z*r + C*z^2 := by
      intro t h
      have hh := mul_nonneg (show 0 ≤ z*(2*z-1.0885) from
        mul_nonneg hp.le (by linarith)) (sub_nonneg.mpr h)
      linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg z)]
    rcases le_total z 0.639 with h|h
    · refine ⟨1.423,close_left z (by linarith) (by linarith),?_⟩
      rcases le_total r 1.423 with h'|h'
      · exact inc _ h'
      · linarith only [mul_nonneg hp.le (sub_nonneg.mpr h'),
          mul_nonneg hn (sq_nonneg z)]
    · exact ⟨_,close_right z (by linarith) hu,inc _ (by linarith)⟩
  obtain ⟨t,ht,ht'⟩ := hchoice
  apply lt_of_mul_lt_mul_left _ (sq_nonneg z)
  linarith only [ht,ht',sq_nonneg (0.2723*p-(1.0885-1.119*z)*z),
    mul_le_mul_of_nonneg_left ha (sq_nonneg z),hb]

/-- Dimensional form. No numerical evaluation of a real square root. -/
theorem join (P K S Z Y A B C : ℝ) (hs : 0 < S) (hz : 0 < Z)
    (he : Z^2 + Y = S^2) (hy : 0 ≤ Y) (hc : Y ≤ 0.69*S^2)
    (hk : K^2 ≤ 1.84827^2*Y)
    (early : 1.119*P-0.07*S ≤ S*A)
    (late : 1.0885*Z*(K-P)-0.2723*(Y-P^2/2)-0.019*Z^2 ≤ Z^2*B)
    (post : 2*(1.423*S-K) ≤ S*C) (hn : 0 ≤ C) :
    1.684 < A+B+C := by
  have hs2 := sq_pos_of_pos hs
  have h1 : 0.556*S ≤ Z := by
    apply le_of_sq_le_sq _ hz.le
    linarith only [he,hc,hs2]
  have h2 : Z ≤ S := le_of_sq_le_sq (by linarith) hs.le
  have h3 : K+1.5*Z ≤ 2.3815*S := by
    apply le_of_sq_le_sq _ (by positivity)
    have hh := sq_nonneg (1.5*K - 1.84827^2*Z)
    linarith only [hh,he,hk,hs2]
  apply scalar_close (P/S) (K/S) (Z/S) A B C _ _ _ _ _ _ hn
  · rwa [le_div_iff₀ hs]
  · rw [div_le_iff₀ hs]; simpa using h2
  · field_simp; linarith only [h3]
  · field_simp; linarith only [early]
  · field_simp; linarith only [late,he]
  · field_simp; linarith only [post]

end Erdos954.Max.Discrete

/-! The analytic induction step for the 188/1000 budget.
No quadrature or real-number oracle is used. -/
namespace Erdos954.Max.Discrete
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem three_parts {n k : ℕ} (h : LastAt (cut n) k) :
    potential n = mass n (indices (rosen k/2)) + mass n (recent (rosen k))
      + mass n (indices n \ indices (cut n)) := by
  have ha : mass n (recent (rosen k)) + mass n (indices (rosen k/2)) =
      mass n (indices (rosen k)) := sum_sdiff (indices_mono (Nat.div_le_self _ _))
  have hb : mass n (indices n \ indices (cut n)) + mass n (indices (cut n)) =
      mass n (indices n) := sum_sdiff (indices_mono (cut_le n))
  rw [add_comm (mass n (indices (rosen k/2))) _,ha,← same_indices h,add_comm,hb]
  rfl

theorem step {n : ℕ} (hn : 1000000 ≤ n) (h : Paid n) :
    (1684:ℝ)/1000 < potential n := by
  let S := Real.sqrt ((n:ℝ)+1)
  have he : S^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hnr : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1000 ≤ S := Real.le_sqrt_of_sq_le (by linarith)
  have sp : 0 < S := by linarith
  obtain ⟨k,hk⟩ := last_exists (cut n)
  let y := rosen k
  have hy : y ≤ n := hk.1.trans (cut_le n)
  have hf : F (cut n) = F y := congrArg Finset.card (same_indices hk)
  have hm := count_cut hs he
  rw [hf,count_at_contact,Nat.cast_succ] at hm
  have hk' : (1000:ℝ) ≤ k := by linarith
  have large : 1000 ≤ y := (show 1000 ≤ k by exact_mod_cast hk').trans (rosen_strict.id_le _)
  have hl : 2 ≤ F (y/2) := rank_iff.mpr (by rw [one_mark]; omega)
  have hc : (y:ℝ) ≤ 0.69*S^2 := by
    have hh : 100*y ≤ 69*(n+1) := by
      have := hk.1
      unfold cut at this
      unfold y
      omega
    have hh' : 100*(y:ℝ) ≤ 69*((n:ℝ)+1) := by exact_mod_cast hh
    linarith
  let Z := Real.sqrt ((n:ℝ)+1-y)
  have hz : 500 ≤ Z := Real.le_sqrt_of_sq_le (by nlinarith only [hc,he,hnr])
  have eq : Z^2 + (y:ℝ) = (n:ℝ)+1 := by
    unfold Z
    rw [Real.sq_sqrt (by linarith)]
    ring
  have paid := paid_down h hy
  have bound : (F y:ℝ)^2 ≤ 1.84827^2*(y:ℝ) := by
    have hh := pow_le_pow_left₀ (by positivity) (upper_exact y (by omega) paid) 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
    linarith only [hh]
  have first := early_mass sp he h ((Nat.div_le_self _ _).trans hy) hl
  have last := late_mass hz eq hy paid large
  have post := post_mass h hs he
  rw [hf] at post
  rw [three_parts hk,show (1684:ℝ)/1000 = 1.684 by norm_num]
  exact join _ _ S Z y _ _ _ sp (by linarith) (eq.trans he.symm)
    (by positivity) hc bound first last post (mass_nn _ _)

/-- The only finite hypothesis required by the analytic induction. -/
theorem induction_paid (base : Paid 1000000) (n : ℕ) : Paid n := by
  induction n with
  | zero => exact paid_down base (by decide)
  | succ n ih =>
    by_cases small : n < 1000000
    · exact paid_down base small
    have ht := step (by omega) ih
    have hz : debt n = 0 := max_eq_left (by linarith)
    unfold Paid
    rw [sum_range_succ,hz,add_zero]
    exact ih

end
end Erdos954.Max.Discrete
