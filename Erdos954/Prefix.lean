module

public import Erdos954.Packing

@[expose] public section

set_option autoImplicit false

/-! A checked prefix of 1,600 positive marks starts the analytic induction
and proves the sharp bound through 1,012,028. -/

namespace Erdos954.Max
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

def longer (i : ℕ) : ℕ :=
  [0,1,3,5,9,13,17,24,31,38,45,53,61,75,87,97,112][i]?.getD 0

theorem longer_valid : Valid longer 16 := by decide +kernel
theorem longer_test : ∀ n < 112, finiteClaim longer 15 n := by decide +kernel

theorem through_111 {n : ℕ} (h : n < 112) :
    6 * solutionCount n ≤ 7*n ∧ (6 * solutionCount n = 7*n ↔ n = 0 ∨ n = 6) :=
  transfer (k:=15) longer_valid h (longer_test n h)

end Erdos954.Max

namespace Erdos954.Max
theorem at_six : solutionCount 6 = 7 := by
  have := (through_111 (n:=6) (by decide)).2.mpr (Or.inr rfl)
  omega

end Erdos954.Max

/-! A polynomial certificate for lower rounding the Abel kernel. The finite
test evaluates only natural numbers in the kernel. A supplied table does
not need to be trusted, and its entries need not be optimal. -/
namespace Erdos954.Max
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def RootTest (d a : ℕ) :=
  a ≤ 20000 ∧ 16*100000000*d*a^2 ≤ (400000000-a^2)^2

instance (d a : ℕ) : Decidable (RootTest d a) := by
  unfold RootTest
  infer_instance

theorem phi_lower {d a : ℕ} (h : RootTest d a) : (a:ℝ) ≤ 10000*phi d := by
  obtain ⟨hl,hh⟩ := h
  have ha : a^2 ≤ 400000000 :=
    (Nat.pow_le_pow_left hl 2).trans (by decide)
  have he : 16*100000000*(d:ℝ)*(a:ℝ)^2 ≤ (400000000-(a:ℝ)^2)^2 := by
    have hu := (Nat.cast_le (α:=ℝ)).mpr hh
    rw [Nat.cast_pow, Nat.cast_sub ha] at hu
    push_cast at hu
    linarith only [hu]
  have hp : (a:ℝ)^2 ≤ 400000000 := by exact_mod_cast ha
  have hsq : (40000*(a:ℝ)*Real.sqrt d)^2 ≤ (400000000-(a:ℝ)^2)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [he]
  have hs := le_of_sq_le_sq hsq (sub_nonneg.mpr hp)
  have hr : ((a:ℝ)+20000*Real.sqrt d)^2 ≤ (20000*Real.sqrt ((d:ℝ)+1))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [hs,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)]
  have := le_of_sq_le_sq hr (by positivity)
  unfold phi
  linarith only [this]

def score (f t : ℕ → ℕ) (k n : ℕ) : ℕ :=
  ∑ i ∈ (range k).filter (fun i => f i ≤ n), t (n - f i)

theorem score_lower {f t : ℕ → ℕ} {k n : ℕ} (h : Valid f k) (hn : n < f k)
    (test : ∀ d ≤ n, RootTest d (t d)) :
    (score f t k n:ℝ) ≤ 10000*potential n := by
  have hf := agree h
  have eq : (range k).filter (fun i => f i ≤ n) = indices n := by
    ext i
    rw [mem_filter,mem_range,mem_indices]
    constructor
    · rintro ⟨hi,hj⟩
      rwa [← hf i hi.le]
    · intro hi
      have hk : i < k := rosen_strict.lt_iff_lt.mp (hi.trans_lt (hn.trans_eq (hf k le_rfl)))
      exact ⟨hk,by rwa [hf i hk.le]⟩
  unfold score potential
  rw [eq,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have hk : i < k := by rw [← eq] at hi; exact mem_range.mp (mem_filter.mp hi).1
  rw [hf i hk.le]
  exact phi_lower (test _ (Nat.sub_le _ _))

def kernelTable (i : ℕ) : ℕ :=
  [20000,8284,6356,5358,4721,4268,3925,3653,3431,3245,3086,2949,2828,2722,2626,2540,2462,2390,2325,2264,2208,2156,2108,2062,2020,1980,1942,1907,1873,1841,1810,1781,1754,1727,1702,1678,1655,1633,1611,1591,1571,1552,1533,1516,1499,1482,1466,1450,1435,1421,1407,1393,1380,1367,1354,1342,1330,1318,1307,1296,1285,1275,1264,1254,1245,1235,1226,1217,1208,1199,1190,1182,1174,1166,1158,1150,1143,1135,1128,1121,1114,1107,1100,1094,1087,1081,1075,1069,1062,1057,1051,1045,1039,1034,1028,1023,1017,1012,1007,1002,997,992,987,982,978,973,969,964,960,955,951,947][i]?.getD 0

def charge (f t : ℕ → ℕ) (k n : ℕ) := 20000000 - 1188 * score f t k n

theorem paid_of_table {f t : ℕ → ℕ} {k N : ℕ} (h : Valid f k) (hn : N ≤ f k)
    (test : ∀ d < N, RootTest d (t d))
    (ok : ∑ n ∈ range N, charge f t k n ≤ 3760000) : Paid N := by
  have hh : ∑ n ∈ range N, 20000000 * debt n ≤ ∑ n ∈ range N, (charge f t k n:ℝ) := by
    apply sum_le_sum
    intro n h₀
    have h₁ := mem_range.mp h₀
    have hs := score_lower (t:=t) h (h₁.trans_le hn) (fun d hd => test d (hd.trans_lt h₁))
    have hc : 20000000 ≤ charge f t k n + 1188*score f t k n := by unfold charge; omega
    have hr : 20000000 ≤ (charge f t k n:ℝ) + 1188*score f t k n := by exact_mod_cast hc
    unfold debt
    rcases max_choice (0:ℝ) (1-1188/2000*potential n) with he|he
    · rw [he,mul_zero]; positivity
    · rw [he]; linarith only [hr,hs]
  rw [← mul_sum, ← Nat.cast_sum] at hh
  have hb : (↑(∑ n ∈ range N, charge f t k n):ℝ) ≤ 3760000 := by exact_mod_cast ok
  unfold Paid
  linarith only [hh,hb]

set_option maxHeartbeats 15000000 in
theorem paid_112 : Paid 112 := by
  apply paid_of_table (t:=kernelTable) longer_valid (by decide)
  · decide +kernel
  · decide +kernel

end Erdos954.Max

/-! Narrow the verified finite prefix to a list of contact inequalities.
Only one point survives the short-gap and end tests from 112 to 174. -/
namespace Erdos954.Max
set_option maxHeartbeats 45000000
set_option maxRecDepth 30000

def until175 (i : ℕ) : ℕ :=
  [0,1,3,5,9,13,17,24,31,38,45,53,61,75,87,97,112,124,139,147,175][i]?.getD 0

theorem valid20 : Valid until175 20 := by decide +kernel

theorem at20 : rosen 20 = 175 := (agree valid20 20 le_rfl).symm.trans (by decide)

theorem at149 : 6 * solutionCount 149 < 7 * 149 := by
  have hh : finiteClaim until175 19 149 := by decide +kernel
  have h := transfer (k:=19) valid20 (by decide) hh
  omega

theorem gap_list : ∀ i < 20, 708*(until175 (i+1)-1) ≤ 833*until175 i ∨
    until175 (i+1) ≤ 112 ∨ (until175 i = 147 ∧ until175 (i+1) = 175) := by
  decide +kernel

theorem through_174 {n : ℕ} (hn : n < 175) :
    6 * solutionCount n ≤ 7*n ∧ (6 * solutionCount n = 7*n ↔ n = 0 ∨ n = 6) := by
  by_cases small : n < 112
  · exact through_111 small
  obtain ⟨k,hk⟩ := last_exists n
  have hk' : k < 20 := rosen_strict.lt_iff_lt.mp (hk.1.trans_lt (hn.trans_eq at20.symm))
  have split := gap_list k hk'
  rw [agree valid20 (k+1) hk',agree valid20 k hk'.le] at split
  have h₁ := hk.1
  have h₂ := hk.2
  rcases split with good|stop|bad
  · have := short_gap (by omega) hk good
    omega
  · omega
  by_cases near : 118*(n-rosen k) ≤ rosen k
  · have := near_unconditional (by omega) hk near
    omega
  by_cases point : n = 149
  · subst n
    have := at149
    omega
  have := before_next hk
  omega

def GapCover (N : ℕ) := ∀ k : ℕ, 20 ≤ k → rosen k ≤ N →
  96*(rosen (k+1)-1) ≤ 109*rosen k ∨ 118*(N-rosen k) ≤ rosen k

/-- Complete gaps use the next contact. The last, possibly incomplete
gap uses the additive saving in the near-contact estimate. -/
theorem finite_by_gaps {N : ℕ} (h : GapCover N) (hN : N ≤ 1012028)
    (n : ℕ) (hn : n ≤ N) (hp : 0 < n) (hne : n ≠ 6) :
    200000 * solutionCount n < 233333*n := by
  by_cases hs : n < 175
  · obtain ⟨hb,he⟩ := through_174 hs
    omega
  obtain ⟨k,hk⟩ := last_exists n
  have hh : 20 ≤ k := by
    by_contra! h'
    have h₁ := (rosen_strict.monotone (show k+1 ≤ 20 by omega))
    have h₂ := hk.2
    rw [at20] at h₁
    omega
  rcases h k hh (hk.1.trans hn) with left|right
  · have := before_next hk
    have := hk.1
    omega
  · exact separated_near hp hk (by omega) (Or.inl (hn.trans hN))

end Erdos954.Max

/-! A purely discrete sufficient condition for the analytic Abel step.
The tangent has a factored cubic remainder. It applies to the actual
Rosen potential with d = 0 allowed. -/
namespace Erdos954.Max
open Finset
noncomputable section
set_option maxHeartbeats 1300000

theorem phi_floor (d : ℕ) : 1 ≤ phi d * Real.sqrt ((d:ℝ)+1) := by
  rw [rationalize,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he : Real.sqrt (d:ℝ) ≤ Real.sqrt ((d:ℝ)+1) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith only [he]

theorem phi_moment {a n : ℕ} (h : a ≤ n) :
    715*((n:ℝ)+1) + 500*a ≤
      729 * (((n:ℝ)+1) * Real.sqrt ((n:ℝ)+1)) * phi (n-a) := by
  let u := Real.sqrt (((n-a:ℕ):ℝ)+1)
  let v := Real.sqrt ((n:ℝ)+1)
  have hp : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have he : v^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hu : u^2 = (n:ℝ)+1-a := by
    unfold u
    rw [Real.sq_sqrt (by positivity), Nat.cast_sub h]
    ring
  have ht : (715*((n:ℝ)+1)+500*a)*u ≤ 729 * (((n:ℝ)+1) * v) := by
    have hc : 0 ≤ (10*u-9*v)^2 * (5*u+9*v) := by positivity
    linarith only [hc,congrArg (fun z => z*u) hu,congrArg (fun z => z*u) he,
      congrArg (fun z => z*v) he]
  apply le_of_mul_le_mul_right _ hp
  have hd : 1 ≤ phi (n-a)*u := phi_floor _
  change _ ≤ 729*(((n:ℝ)+1)*v)*phi (n-a)*u
  rw [mul_assoc _ (phi (n-a))]
  exact ht.trans (le_mul_of_one_le_right (by positivity) hd)

def momentFloor (k : ℕ) := 2*k^3 + 9*k^2 - 17*k

theorem first_moment (k : ℕ) : momentFloor k ≤ 24 * ∑ i ∈ range k, rosen i := by
  have hl : 2*k^3 + 9*k^2 ≤ 24 * (∑ i ∈ range k, rosen i) + 17*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      nlinarith only [ih,quadratic_floor k]
  unfold momentFloor
  omega

theorem potential_moment (n : ℕ) :
    24*715*(F n:ℝ)*((n:ℝ)+1) + 500*momentFloor (F n) ≤
      24*729*(((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1)) * potential n := by
  have hh : ∑ i ∈ indices n, (715*((n:ℝ)+1) + 500*rosen i) ≤
      ∑ i ∈ indices n, 729*(((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1))*phi (n-rosen i) :=
    sum_le_sum (fun _ hi => phi_moment (mem_indices.mp hi))
  rw [sum_add_distrib, sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,← Nat.cast_sum] at hh
  have h := first_moment (F n)
  rw [← initial_segment] at h
  have ht : (momentFloor (F n):ℝ) ≤ 24 * ((∑ i ∈ indices n, rosen i : ℕ):ℝ) :=
    by exact_mod_cast h
  unfold potential F at *
  linarith only [hh,ht]

/-- At height T - 1 a lower bound with k terms. It suffices to
verify this single integer inequality at the right end of each gap. -/
def MomentPass (k T : ℕ) : Prop :=
  (1684*24*729)^2 * T^3 <
    (1000*(24*715*k*T + 500*momentFloor k))^2

instance (k T : ℕ) : Decidable (MomentPass k T) := by
  unfold MomentPass
  infer_instance

theorem moment_step {n k Y : ℕ} (hf : F n = k) (hn : n < Y) (test : MomentPass k Y) :
    (1684:ℝ)/1000 < potential n := by
  let T : ℝ := (n:ℝ)+1
  have ht : 0 < T := by unfold T; positivity
  have ty : T ≤ (Y:ℝ) := by unfold T; exact_mod_cast (show n+1 ≤ Y from hn)
  have hy : 0 < (Y:ℝ) := ht.trans_le ty
  have sq : (1684*24*729*(Y:ℝ)*Real.sqrt Y)^2 <
      (1000*(24*715*(k:ℝ)*Y + 500*momentFloor k))^2 := by
    rw [mul_pow,Real.sq_sqrt hy.le,mul_pow,mul_assoc _ ((Y:ℝ)^2), ← pow_succ]
    unfold MomentPass at test
    exact_mod_cast test
  have h := lt_of_pow_lt_pow_left₀ 2 (by positivity) sq
  have h1 := mul_lt_mul_of_pos_right h ht
  have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ty)
    (show (0:ℝ) ≤ 1684*24*729*Y*T by positivity)
  have h3 := mul_le_mul_of_nonneg_left ty (show (0:ℝ) ≤ 500*momentFloor k by positivity)
  have h4 := potential_moment n
  rw [hf] at h4
  change 24*715*(k:ℝ)*T+500*momentFloor k ≤ 24*729*(T*Real.sqrt T)*potential n at h4
  have h5 := mul_le_mul_of_nonneg_right h4 hy.le
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 24*729*T*Real.sqrt T*Y by positivity)
  linarith only [h1,h2,h3,h5]

end
end Erdos954.Max

namespace Erdos954.Max
open Finset
set_option maxHeartbeats 800000

/-- Only one integer comparison per complete gap for each application. -/
def GapTests (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i < k, i < 20 ∨ 96*(f (i+1)-1) ≤ 109*f i

def AbelTests (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i < k, i < 16 ∨ MomentPass (i+1) (f (i+1))

instance (f : ℕ → ℕ) (k : ℕ) : Decidable (GapTests f k) := by
  unfold GapTests
  infer_instance

instance (f : ℕ → ℕ) (k : ℕ) : Decidable (AbelTests f k) := by
  unfold AbelTests
  infer_instance

theorem gaps_of_prefix {f : ℕ → ℕ} {k N : ℕ}
    (valid : Valid f k) (gt : GapTests f k) (final : 118*(N-f k) ≤ f k) :
    GapCover N := by
  intro i hi hN
  by_cases h : i < k
  · have := (gt i h).resolve_left (by omega)
    rw [agree valid i h.le,agree valid (i+1) h] at this
    exact .inl this
  · have hl := rosen_strict.monotone (show k ≤ i by omega)
    rw [agree valid k le_rfl] at final
    exact .inr (by omega)

theorem a16 : rosen 16 = 112 := (agree longer_valid 16 le_rfl).symm.trans (by decide)

theorem moment_prefix {f : ℕ → ℕ} {k n : ℕ}
    (valid : Valid f k) (atests : AbelTests f k) (start : 112 ≤ n) (hn : n < f k) :
    (1684:ℝ)/1000 < potential n := by
  obtain ⟨i,hi⟩ := last_exists n
  have hik : i < k := rosen_strict.lt_iff_lt.mp
    (hi.1.trans_lt (hn.trans_eq (agree valid k le_rfl)))
  have hi16 : 16 ≤ i := by
    by_contra! h
    have := rosen_strict.monotone (show i+1 ≤ 16 from h)
    rw [a16] at this
    have := hi.2
    omega
  have test := (atests i hik).resolve_left (by omega)
  rw [agree valid (i+1) hik] at test
  exact moment_step (last_count hi) hi.2 test

theorem paid_succ {n : ℕ} (h : Paid n) (step : (1684:ℝ)/1000 < potential n) :
    Paid (n+1) := by
  have hz : debt n = 0 := max_eq_left (by linarith)
  unfold Paid
  rw [sum_range_succ,hz,add_zero]
  exact h

theorem paid_prefix {f : ℕ → ℕ} {k : ℕ}
    (valid : Valid f k) (atests : AbelTests f k) : Paid (f k) := by
  suffices ∀ n ≤ f k, Paid n from this _ le_rfl
  intro n
  induction n with
  | zero => intro _; exact paid_down paid_112 (by decide)
  | succ n ih =>
    intro h
    by_cases small : n < 112
    · exact paid_down paid_112 small
    · exact paid_succ (ih (by omega)) (moment_prefix valid atests (by omega) h)

def UpTo (N : ℕ) : Prop := ∀ n ≤ N, 0 < n → n ≠ 6 →
  200000 * solutionCount n < 233333*n

theorem max_prefix {f : ℕ → ℕ} {k N : ℕ}
    (valid : Valid f k) (gt : GapTests f k) (final : 118*(N-f k) ≤ f k)
    (hN : N ≤ 1012028) :
    UpTo N := finite_by_gaps (gaps_of_prefix valid gt final) hN

end Erdos954.Max

namespace Erdos954.Max.Pack.Base1600
set_option maxHeartbeats 150000000
set_option maxRecDepth 90000
def data : ℕ := 0xf5004f5002f4f32f4f26f4f1ef4f18f4f16f18d1f18caf18a9f18a5f18a1f17e8f17bdf17b1f17a9f17a3f17a1efa78efa69efa5defa55efa4fefa4ded98fed980ed974ed96ced966ed964eb76deb766eb67eeb67ceb454eb43feb437eb431eb42fea422ea418ea416e7804e77dfe77d9e77c9e77c2e773fe7738e7721e7717e7715e4cbee4cafe4c9ae4c8ce4c8ae4c84e4be5e4bd2e4bd0e1f93e1f91e1e69e1e61e1e5fe134ee1342e133ee1306e12fee12f4e12f2df430df425df41ddf415df413dd227dd20add1eddd1dedd1d2dd1cadd1c4dd1c2dbe0ddb1e5db1d1db1c9db1c3db1c1d9dadd9d9ed9d92d9d8ad9d84d9d82d72a4d7296d727fd726ad7262d725cd725ad6ea1d6e9ad6e8cd6e8ad3952d3930d392ed373bd3726d3718d3716d3710d364dd3639d3637d251bd2517d2513d0efcd0efad0ef4cf9dfcf8f6cf8e0cf8d1cf8c5cf8bdcf8b7cf8b5cd7b4cd79bcd78ccd784cd778cd772cd770cc2a8cc299cc293cc291cae80cae6bcada6cad9ccad9ac801cc8014c800cc7f1dc7f0ec7ef8c7ee9c7eddc7ed5c7ecfc7ecdc5ee3c5ecec5eccc5ebac5eb8c5e20c5e10c54f9c54f7c34afc34adc33afc33a7c339bc3395c3393c32d6c1378c136ec135cc1354c1350c134cc098dc0987c0985bf35cbf354bf34ebf34cbde3dbde27bde18bde0cbde04bddfebddfcbb31abb318bb2eabb2d8bb2d4bb2d0bb000baff2bafecbafeabaf19b90eeb90dfb90c3b90bdb90bbb85c6b85beb85b8b85b6b708fb7081b7071b7065b7063b705db6595b6593b64d6b2e2ab2e15b2e05b2e03b2d8cb2d7db2d75b2d69b2d67b2d61b242db2421b2419b2413b2411af81daf81baf811af7f1af7e9af7e1af7d7af7d5af000aeffaae122ae10cae0eaae0e8addf1addefad0faad0f8ad0f2ab4a4ab48eab47cab470ab469ab465ab3b7ab3adab3aba8251a822fa8225a820ba8207a8203a8188a8166a8164a7261a7256a724ca724aa6129a6127a5e29a5e19a5e0fa5e0da47fba47eca47e6a47e4a3effa3ef1a3eefa27d2a27afa27ada279fa2798a278ca278aa10aca10a4a109ea109ca08c4a08c2a07a4a07a29eb7c9eb6d9eb619eb599eb539eb519da659da519da429da3a9da2e9da2c9b2189b20c9b20a9b1659af2f9af279af199af139af119ae439ae41998129980a997e7997df997d9997d797ac997aba97ab297aa697aa497a9e962e2962cc962bd962b1962a9962a3962a194fd494fcc94f9b94f9994db794db392c8092c7892c6c92c6492c629296e9295f929539294b929459294390156901479013190122901169010e90108901068f54c8f5398f5298f5228ee228ee208cac28cabe8caac8caa48caa08ca008c9fa8c9f88c2d78bef18bebe8beb68beb08beae894798946f8945f8945d89396893818937989373893718909f89097877a78779b877938778b8746487458874508744a874488556f8556d855538554d8554b8484a84846848428453b845338452d8452b8271c8270d826fa826d3826c7826bf826b9826b781be981be181bdb81bd97f9b57f9b37f9a07f99a7f9987f8b47f8b27f6c97f6c77e3a27e3897e3877e2e07e2de7d88d7d87b7d8777d8737d0967c89e7c89a7ba997ba897ba7d7ba757ba6f7ba6d7b367799327990e798fc798f2798de798d4798d2798847840c78404783fe783fc77a0a779fe779f6779f0779ee7700677004762c0762b4762ac762a6762a474dcd74dc174db974db374db1741b6741ab741a37419f7419872da872da672caf72cad724967248e72488724867138071371713657135d713577135570357703516fe6d6fe6b6fe586fe526fe506e2276e20a6e1fb6e1ec6e1e86e1d16e1cf6e1696c9236c9176c90c6c8e76c8db6c8d36c8cd6c8cb6abd56abd36abb96abb76ab156ab0f6ab0d69daa69da869da269d9369d8c69bf0688c9688c3687d5687c9687c1687bb687b9674b7674a26749a674946749265c6a65c6865c5665c5465b9265b8a65b8265b6f65b6d6473c6472c6472864721646ea646e663e4e63e4a62a1762a156282b6281b6280f6280b62807627666275360823608216072b6070860700606e5606dd606d7606d55fcda5fcd25fcd05eed65eeca5eec25eeae5eeac5dac05dab15daa55da9d5da975da955ccb75ccab5cca35cc9d5cc9b5c18e5c1795c1715c16b5c1695a7615a75b5a7595a44a5a4485a4355a42d5a4275a4255987f598795987758f5358f5158e8058e6c57e4557e4357e2957e2757e215794e56d1e56d0f56d0356cfb56cf556cf356535557ef557df557d3557cb557c3557c1542c5542c3542af542a154293542915427e5427c52bcc52bbd52ba852ba052b9a52b9852b0452afc51ec251eba51eb451eb2508ab5088e5087f50878508655085d5085b4f8ba4f8b84f8b24f76c4f76a4f4784f4764e88a4e8864e7724e7664e7604e75e4d6624d65a4d6464d63e4d6384d6364c2144c20c4c2014c1f94c1f74c1744bd204bd1a4bd184aa204a9f14a9ed4a9404a93c4a9314a12a4a12849e0749df549df3491fc491f5491e9491e7490fe487eb487e047bea47be347bd547bcf47bcd473cd473be46ddc46dd646dd4469ce469b7469b545d8f45d8745d8145d7f450b1450a24509a4508e4508c4508643c9643c8f43c7943c7143b8043b7543b7143b6a42d3842d2d42d2242d1842d1641d2941d2141d1d41d1941b5e41b5441b5240e2440e1540e0940e0140dfb40df93fd363fd2a3fd223fd1c3fd1a3f1ee3f1e63f1e03f1de3ed063ecfe3ecf83ecf63dbd53dbba3dbb23dbac3dbaa3d7f83d7f23d7f03cef73cef33cee33c6c93c6c13c6bb3c6b93c3d33c3cc3aebb3aea73ae973ae903ae7d3ae793ae753acab3aca739ca339c8639c7f39c6b39c6939c6339398393903938a393883887c388743886e3886c3837c3837a37c5437c4c37c46378753787336c4f36c4736c4136c3336c313684f3684d3614b3613d3613b356573560f35603355fb355f5355f3351153510d3411a34104340fc340f0340ea340e83402b335da335bf335b7335b1335af32cdd32cd532cca325e8325e6323ed323d8323d6316cf316cd316ba316b2316ac316aa30ac330ab9309e5309e3309bb309b4301bd2feab2fea32fe9d2fe9b2f6aa2f6a42f28a2f2842f2822f1cb2f1c92dd962dd872dd712dd622dd562dd4e2dd482dd462d4812d47b2d4792d27c2d27a2cb852cb592cb512c45a2c4382c4322c4302b8422b8402b82d2b8252b81f2b81d2b0592ae4e2ae462ae402ae3e2a76e2a75b2a2342a2092a2032a20129c2729c1b29c1029109290f6290eb290df290d8290bf290bd27c3427c2527c1627c0827bd527bcd27bc127bbb27bb9271ed271c9271bd271bb26d1826c07267ff267f7267eb267e9264f125dcf25cf025cee25bd425bd2256c6256c4252b8252b2252b024ac324abb24ab524ab3241d8241ca241bc241b4241b0241ac2326523259232552319d23191231892318323181226942268022678226722267022068220602204c2204a2174e2174321739217372172d20f6c20f6520f5120f4f20f4920342203332032b2031f2031d203171fc4a1fc461fb631fb611f30d1f3071f3051f2681f2641ec181ec101ec0a1ec081e33b1e3311e3081e2fa1e2f81dd231dd131dd111dc3a1d6031d6011d4161d40a1d4081cd191ccea1cce01ccde1c7db1c7d51c7d31c1ec1c1e61c1e41bcdf1bcdd1bbf91bbf71b5d51b5d31b5121b50c1b50a1acb01acae1ac941ac8e1ac8c1a3ce1a3a01a39e1a38c1a38a1a2de19c8719c8319c7f198c5198c3196a61969e1969718d9518d7f18d7318d6b18d6318d6118d08182991828e182831827b18279181931818b17696176941767f1765d1765b1759f1759d16d8816d5516d4e16d3f16d3916d371658e1658816574165721606b160671605f15d4815d4215d40157611575b157591544b154431543d1543b14b4d14b3f14b2a14b2414b221493d14931143361432e143281432613f5913f5313f5113b1513b1313b0d13341133391332d13327133251324212f2012f1e12c25128ff128f1128eb128e9125181250e1220712200121f9121eb11bfe11bf811bf611803117f9117f7116f7116f5110f4110ee110e0110de10f0a10f06109d1109cb109c9107da107d2107d0100bc100b5100a7100a11009f0fbcd0fbc30fbc10f8ca0f8b70f8b30f4c60f4c00f4a50f4a30ef9c0ef960ef880ef860ecd90ebce0ebc80e7b00e7a80e7a20e7a00e19b0e18d0e1850e1810e17d0dcab0dca40dc8f0dc8d0dbbc0d5730d5710d5670d5570d5550d2b60d2b40d1bd0d1bb0ca810ca750ca6e0ca600ca5e0c9990c8aa0c8a80c1950c1770c16b0c15c0c1540c1520bf7f0bd950bd8a0bd7e0b8940b88c0b86f0b8680b5610b5570b5550b1560b14e0b1460b1440ad580ad500ad480ad460ac700a8600a85a0a8580a5260a5220a51e0a5080a35f0a1590a15709f4009f3e09c5109c0f09c0709c0109bff09662096260961e09618096160933d09339093320915608f3908f1608f1408f0e08b2008b1808b0e08b0c0882708825086260861c0861a0841408412082450824307f1907f1307f0507f0307d1b07d1907b0507aff07afd0772207705076fe076e9076e70741707415071170711307101070f6070f206e2906e1f06e1d06b0906acd06acb06ac50680d0680b067f2065dc065c8065c60650e0630706301061e3061e105fef05fed05eee05eec05ce105cdd05cce05af805af105ae1056fa056f3056d5056d10560f05609053c8053c0053ba053b804fed04fe304fe104fab04fa904de004dde04bcd04bc704bc504abb04ab9048a7048a304893046f4046ed04699044af044ad0448c04403041b6041b404194041920402503fc103f9e03daf03da903da703ca903ca703ab703a9b03a9503a93037bd037b9037a60379f0379b034c5034bd034ab034a70348d032b6032b0032ae030af030a7030a10309f02ed202ea002e9e02df402d4c02d4a02baf02ba502ba3029d3029980299402990028e3027c3027c1026e10266902662025f6024ca024c80245d02456022c8022c602287021da021d202074020700206801f9101f6201f5701df801de401d7a01d7801c7a01c7801b8301b6c01b6a01a7e01a7c019800196c0196a0187201870017880176c0176a016a2016a001602016000149b0148f0148d01457013f3013f101291012850127d0127b011ab011a7011650107f010780107400f9600f9200f8e00e7a00e7800e7200e3f00d8d00d8b00d3c00d3100c6a00c6600c6200b8800b8200b8000aa400a9a00a9800a2100a1f009b90097f00937009350089300891008530080c0080a007a800765007630072d006830067f0067b00640005fe005fc0059a005930051a0051800512004b4004b200432004300042a003ef003e80038b0038900348003440030800301002ce002a50029d002670025b0022400222001e0001de001bd001ae001820017a0015d00139001350011500109000f2000db000cd000b6000af000930008b0007c0007000061000570004b0003d000350002d000260001f00018000110000d0000900005000030000100000
def marks (i : ℕ) : ℕ := (data >>> (20*i)) % 1048576
theorem compressed : Fast marks 1600 22 1003525 := by decide +kernel
theorem checked : Valid marks 1600 := compressed.check.valid
theorem last_eq : rosen 1600 = 1003524 :=
  (agree checked 1600 le_rfl).symm.trans (by decide +kernel)
theorem gaps : GapTests marks 1600 := by decide +kernel
theorem abelTests : AbelTests marks 1600 := by decide +kernel
theorem base_case : Paid 1003524 := by
  rw [← last_eq,← agree checked 1600 le_rfl]
  exact paid_prefix checked abelTests
theorem maximum : UpTo 1012028 := max_prefix checked gaps (by decide +kernel) le_rfl

end Erdos954.Max.Pack.Base1600
