module

public import Erdos954.Counting

@[expose] public section

set_option autoImplicit false

/-! Carry-safe Kronecker substitution. All checks use natural arithmetic. -/
namespace Erdos954.Max.Pack
open Finset
set_option maxHeartbeats 900000
variable {b n N X Y x y m k : ℕ}

def geo (b n : ℕ) := (b^n-1)/(b-1)

theorem geo_sum (hb : 1 < b) (t : ℕ) :
    geo b t = ∑ i ∈ range t, b^i := by
  have aux : (b-1)*(∑ i ∈ range t, b^i)+1 = b^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, Nat.mul_add, add_right_comm, ih, pow_succ]
      nlinarith only [Nat.sub_add_cancel (show 1 ≤ b by omega),
        congrArg (fun u => u*b^t) (Nat.sub_add_cancel (show 1 ≤ b by omega))]
  unfold geo
  rw [← aux,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]

theorem geo_mul (hb : 1 < b) (n : ℕ) :
    (b-1)*geo b n + 1 = b^n := by
  rw [geo_sum hb]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.mul_add,add_right_comm,ih,pow_succ]
    nlinarith only [congrArg (fun u => u*b^n) (Nat.sub_add_cancel (show 1 ≤ b by omega))]

theorem geo_add (hb : 1 < b) (u v : ℕ) :
    geo b (u+v) = geo b u + b^u * geo b v := by
  simp only [geo_sum hb, sum_range_add,pow_add,mul_sum]

/-- At position n the coefficient is x, and every lower digit is jointly
bounded by m times the repunit. No restrictions on higher digits. -/
def Part (b n X x m : ℕ) : Prop :=
  ∃ l r : ℕ, X = l + b^n * (x + b*r) ∧ l ≤ m * geo b n

theorem Part.add (h : Part b n X x m) (g : Part b n Y y k) :
    Part b n (X+Y) (x+y) (m+k) := by
  obtain ⟨l,r,rfl,hl⟩ := h
  obtain ⟨u,v,rfl,hu⟩ := g
  exact ⟨l+u,r+v,by ring,by rw [add_mul]; exact Nat.add_le_add hl hu⟩

theorem Part.scale (c : ℕ) (h : Part b n X x m) :
    Part b n (c*X) (c*x) (c*m) := by
  obtain ⟨l,r,rfl,hl⟩ := h
  exact ⟨c*l,c*r,by ring,by rw [mul_assoc c m]; exact Nat.mul_le_mul_left c hl⟩

theorem Part.sum {ι : Type} (S : Finset ι) (f g j : ι → ℕ)
    (h : ∀ i ∈ S, Part b n (f i) (g i) (j i)) :
    Part b n (∑ i ∈ S, f i) (∑ i ∈ S, g i) (∑ i ∈ S, j i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨0,0,by simp,by simp⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Part.low (hb : 1 < b) (h : Part b n X x m) (hm : m < b) :
    ∃ r : ℕ, X / b^n = x + b*r := by
  obtain ⟨l,r,rfl,hl⟩ := h
  have hlt : l < b^n := by
    have := Nat.mul_le_mul_right (geo b n) (show m ≤ b-1 by omega)
    have := geo_mul hb n
    omega
  exact ⟨r, by rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hlt,zero_add]⟩

theorem Part.digit (hb : 1 < b) (h : Part b n X x m) (hm : m < b) (hx : x < b) :
    X / b^n % b = x := by
  obtain ⟨r,hr⟩ := h.low hb hm
  rw [hr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

theorem part_hi (h : n < k) (X : ℕ) : Part b n (b^k*X) 0 0 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k from h)
  refine ⟨0,b^t*X,?_,by simp⟩
  rw [ht,pow_add,pow_succ]
  ring

theorem part_pow (hb : 1 < b) (s : ℕ) :
    Part b n (b^s) (if s = n then 1 else 0) 1 := by
  rcases lt_trichotomy s n with h|h|h
  · rw [ite_eq_right h.ne]
    refine ⟨b^s,0,by simp,?_⟩
    rw [one_mul,geo_sum hb]
    exact single_le_sum (f:=fun i => b^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
  · subst s; exact ⟨0,0,by simp,by simp⟩
  · rw [ite_eq_right h.ne']
    obtain ⟨l,r,he,hl⟩ := part_hi (b:=b) h 1
    rw [mul_one] at he
    exact ⟨l,r,he,by simp at hl; omega⟩

theorem part_shift (hb : 1 < b) (hn : n < N) (s : ℕ) :
    Part b n (b^s * geo b N) (if s ≤ n then 1 else 0) 1 := by
  by_cases h : s ≤ n
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ N by omega)
    rw [ite_eq_left h,hw,geo_add hb,geo_add hb t 1,ht,pow_add]
    refine ⟨b^s*geo b t,geo b w,?_,?_⟩
    · rw [show geo b 1 = 1 by simp [geo_sum hb],pow_succ]; ring
    · rw [one_mul,geo_add hb]; omega
  · rw [ite_eq_right h]
    obtain ⟨l,r,he,hl⟩ := part_hi (b:=b) (lt_of_not_ge h) (geo b N)
    exact ⟨l,r,he,by simp at hl; omega⟩

theorem part_geo (hb : 1 < b) (hn : n < N) : Part b n (geo b N) 1 1 := by
  simpa using part_shift hb hn 0

theorem part_square (hb : 1 < b) (hn : n < N) :
    Part b n (geo b N * geo b N) (n+1) N := by
  have hh := Part.sum (b:=b) (n:=n) (range N) (fun i => b^i * geo b N)
    (fun i => if i ≤ n then 1 else 0) (fun _ => 1) (fun i _ => part_shift hb hn i)
  have he : (range N).filter (fun i => i ≤ n) = range (n+1) := by
    ext; simp; omega
  rw [← sum_mul,← geo_sum hb, sum_boole, he] at hh
  simpa using hh

end Erdos954.Max.Pack

namespace Erdos954.Max.Pack
open Finset
set_option maxHeartbeats 900000
variable {b n N X Y x y m k w T : ℕ}

def base (w : ℕ) := 2^(w+1)
theorem base_eq (w : ℕ) : base w = 2*2^w := by rw [base,pow_succ,mul_comm]
theorem base_gt (w : ℕ) : 1 < base w := by
  rw [base_eq]
  have := Nat.two_pow_pos w
  omega

/-- Check the high bit of the guarded difference at every marked position. -/
def passes (w N X Y T : ℕ) : Prop :=
  (((2^w * geo (base w) N + X + (base w)^N * Y - Y) >>> w) &&& T) = T

instance (w N X Y T : ℕ) : Decidable (passes w N X Y T) := by
  unfold passes
  infer_instance

theorem bit_lower {E : ℕ} (ht : T / (base w)^n % base w = 1)
    (h : ((E >>> w) &&& T) = T) :
    2^w ≤ E / (base w)^n % base w := by
  have t := congrArg (fun z : ℕ => z.testBit 0) ht
  simp only [base,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    Nat.zero_add] at t
  have h₀ : T.testBit ((w+1)*n) = true := by simpa using t
  have h₁ := congrArg (fun z : ℕ => z.testBit ((w+1)*n)) h
  simp only [Nat.testBit_and, h₀,Nat.testBit_shiftRight,Bool.and_true] at h₁
  apply Nat.ge_two_pow_of_testBit
  simp only [base,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    Nat.lt_succ_self,decide_true,Bool.true_and]
  exact h₁

theorem div_pair (l r p : ℕ) (hp : 0 < p) :
    l/p + r/p ≤ (l+r)/p ∧ (l+r)/p ≤ l/p+r/p+1 := by
  have he : l+r = p*(l/p+r/p)+(l%p+r%p) := by
    rw [mul_add]; have := Nat.div_add_mod l p; have := Nat.div_add_mod r p; omega
  simp only [he,Nat.mul_add_div hp]
  have hh : (l%p + r%p)/p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr
    (by have := Nat.mod_lt l hp; have := Nat.mod_lt r hp; omega)
  have := Nat.zero_le ((l%p + r%p)/p)
  omega

theorem no_wrap {A D H a d e : ℕ} (hb : b = 2*H) (hy : y < H)
    (hA : A = H+x+b*a) (hD : D = y+b*d)
    (hl : e+D ≤ A) (hu : A ≤ e+D+1) (he : H ≤ e%b) :
    y ≤ x := by
  by_contra! h
  have hp : 0 < b := by omega
  have ht := Nat.mod_lt e hp
  have hr := Nat.div_add_mod e b
  by_cases hh : a ≤ e/b+d
  · have := Nat.mul_le_mul_left b hh
    rw [mul_add] at this
    omega
  · have := Nat.mul_le_mul_left b (show e/b+d+1 ≤ a by omega)
    rw [mul_add,mul_add,mul_one] at this
    omega

/-- The extra high block ensures the subtraction cannot saturate.
No borrow assumption is needed on any lower position. -/
theorem passes_sound (hn : n < N)
    (pX : Part (base w) n X x m) (pY : Part (base w) n Y y k)
    (hm : m < 2^w) (hk : k < 2^w) (hy : y < 2^w)
    (ht : T / (base w)^n % base w = 1)
    (ok : passes w N X Y T) : y ≤ x := by
  let b := base w
  let H := 2^w
  let A := H*geo b N + X + b^N*Y
  have hb : 1 < b := base_gt _
  have h2 : b = 2*2^w := base_eq _
  have pa : Part b n A (H+x) (H+m) := by
    have hh := (((part_geo hb hn).scale H).add pX).add (part_hi hn Y)
    simpa [A] using hh
  obtain ⟨a,ha⟩ := pa.low hb (by unfold H; omega)
  obtain ⟨d,hd⟩ := pY.low hb (by omega)
  have he : Y ≤ A := by
    have hi : 1 ≤ b^N := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul_right Y hi
    unfold A
    omega
  have hh := div_pair (A-Y) Y (b^n) (by positivity)
  rw [Nat.sub_add_cancel he] at hh
  exact no_wrap h2 hy ha hd hh.1 hh.2 (bit_lower ht ok)

end Erdos954.Max.Pack

namespace Erdos954.Max.Pack
open Finset
set_option maxHeartbeats 900000
variable {b n N k : ℕ} {f : ℕ → ℕ}

/-- The degree is the *value* of a mark. The number of terms is K,
including the origin. -/
def poly (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => poly b f i + b^(f i)

theorem poly_sum (b : ℕ) (f : ℕ → ℕ) (K : ℕ) :
    poly b f K = ∑ i ∈ range K, b^(f i) := by
  induction K with
  | zero => simp [poly]
  | succ i ih => rw [poly,ih,sum_range_succ]

def weight (b : ℕ) (f : ℕ → ℕ) (K : ℕ) :=
  poly b f K * poly b f K + poly b (fun i => f i + f i) K

theorem poly_tri (b : ℕ) (f : ℕ → ℕ) (K : ℕ) :
    weight b f K = 2 * ∑ p ∈ wedge K, b^(f p.1 + f p.2) := by
  have hd : (↑(range K) : Set ℕ).PairwiseDisjoint
      (fun t => (range (t+1)) ×ˢ ({t} : Finset ℕ)) := by
    intro a _ c _ hac
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact hac ((mem_singleton.mp (mem_product.mp hp).2).symm.trans
      (mem_singleton.mp (mem_product.mp hq).2))
  rw [wedge,sum_biUnion hd]
  simp only [sum_product,sum_singleton,pow_add,← sum_mul,← poly_sum]
  clear hd
  unfold weight
  induction K with
  | zero => simp [poly]
  | succ k ih =>
    rw [sum_range_succ]
    simp only [poly,pow_add] at ih ⊢
    linarith only [ih]

def tri (f : ℕ → ℕ) (K n : ℕ) :=
  ((wedge K).filter (fun p => f p.1 + f p.2 ≤ n)).card

theorem tri_count (h : f 0 = 0) (k n : ℕ) :
    tri f (k+1) n = pairCount f k n + 1 := by
  have eq : (wedge (k+1)).filter (fun p => f p.1 + f p.2 ≤ n) =
      insert (0,0) (region f k n) := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_wedge,mem_insert,Prod.mk.injEq,mem_region]
    by_cases hj : j = 0
    · subst j
      by_cases hi : i = 0
      · simp [hi,h]
      · omega
    · omega
  have orig : (0,0) ∉ region f k n := by simp [mem_region]
  rw [tri,eq,card_insert_of_notMem orig]
  rfl

theorem tri_le (f : ℕ → ℕ) (K n : ℕ) :
    2 * tri f K n ≤ K*(K+1) := by
  rw [← wedge_size]
  exact Nat.mul_le_mul_left 2 (card_filter_le _ _)

theorem part_count (hb : 1 < b) (hn : n < N) (f : ℕ → ℕ) (K : ℕ) :
    Part b n (weight b f K * geo b N) (2*tri f K n) (K*(K+1)) := by
  have hh := Part.sum (b:=b) (n:=n) (wedge K)
    (fun p => b^(f p.1 + f p.2) * geo b N)
    (fun p => if f p.1 + f p.2 ≤ n then 1 else 0)
    (fun _ => 1) (fun p _ => part_shift hb hn _)
  rw [← sum_mul, sum_boole] at hh
  rw [poly_tri,mul_assoc,← wedge_size]
  simpa [tri] using hh.scale 2

def Increasing (f : ℕ → ℕ) (K : ℕ) :=
  ∀ i < K, f i < f (i+1)

instance (f : ℕ → ℕ) (K : ℕ) : Decidable (Increasing f K) := by
  unfold Increasing
  infer_instance

theorem Increasing.lt (h : Increasing f k) {i j : ℕ}
    (hij : i < j) (hj : j ≤ k) : f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl|hlt
    · exact h _ hj
    · exact (ih hlt (by omega)).trans (h j hj)

theorem marker (hb : 1 < b) (h : Increasing f k) (hk : k+1 < b)
    {i : ℕ} (hi : i ≤ k) : poly b f (k+1) / b^(f i) % b = 1 := by
  have eq : (range (k+1)).filter (fun j => f j = f i) = {i} := by
    ext j
    rw [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨hj,he⟩
      rcases lt_trichotomy j i with lt|lt|lt
      · exact False.elim ((h.lt lt hi).ne he)
      · exact lt
      · exact False.elim ((h.lt lt (Nat.le_of_lt_succ hj)).ne he.symm)
    · rintro rfl; exact ⟨by omega,rfl⟩
  have hh := Part.sum (b:=b) (n:=f i) (range (k+1))
    (fun j => b^(f j)) (fun j => if f j = f i then 1 else 0)
    (fun _ => 1) (fun j _ => part_pow hb _)
  rw [← poly_sum,sum_boole,eq] at hh
  have hp : Part b (f i) (poly b f (k+1)) 1 (k+1) := by simpa using hh
  exact hp.digit hb hk hb

end Erdos954.Max.Pack

namespace Erdos954.Max.Pack
open Finset
set_option maxHeartbeats 900000
variable {f : ℕ → ℕ} {k w N : ℕ}

/-- Two polynomial comparisons suffice. They certify every height,
including the zero height and the final marked height. -/
def Check (f : ℕ → ℕ) (k w N : ℕ) : Prop :=
  f 0 = 0 ∧ Increasing f k ∧ f k < N ∧ (k+1)*(k+2) < 2^w ∧ 2*N < 2^w ∧
  passes w N (weight (base w) f (k+1) * geo (base w) N)
    (2*(geo (base w) N * geo (base w) N)) (geo (base w) N) ∧
  passes w N (2*(geo (base w) N * geo (base w) N))
    (weight (base w) f (k+1) * geo (base w) N) (poly (base w) f (k+1))

instance (f : ℕ → ℕ) (k w N : ℕ) : Decidable (Check f k w N) := by
  unfold Check
  infer_instance

theorem Check.cover (c : Check f k w N) {n : ℕ} (hn : n < N) :
    n ≤ pairCount f k n := by
  obtain ⟨hz,_,_,hk,hh,ok,_⟩ := c
  have hb := base_gt w
  have h := passes_sound hn (part_count hb hn f (k+1))
    ((part_square hb hn).scale 2) hk hh (by omega)
    ((part_geo hb hn).digit hb hb hb) ok
  rw [tri_count hz] at h
  omega

theorem Check.tight (c : Check f k w N) {i : ℕ} (hi : i ≤ k) :
    pairCount f k (f i) ≤ f i := by
  obtain ⟨hz,inc,ht,hk,hh,_,ok⟩ := c
  have hn : f i < N := by
    rcases hi.eq_or_lt with rfl|lt
    · exact ht
    · exact (inc.lt lt le_rfl).trans ht
  have hb := base_gt w
  have hu : k+1 < base w := by
    rw [base_eq]
    have := Nat.mul_le_mul_left (k+1) (show 1 ≤ k+2 by omega)
    nlinarith
  have h := passes_sound hn ((part_square hb hn).scale 2)
    (part_count hb hn f (k+1)) hh hk ((tri_le _ _ _).trans_lt hk)
    (marker hb inc hu hi) ok
  rw [tri_count hz] at h
  omega

theorem Check.valid (c : Check f k w N) : Valid f k := by
  refine ⟨c.1,?_⟩
  intro j hj
  have hi := c.2.1
  have endlt : f (j+1) < N := by
    rcases (show j+1 ≤ k from hj).eq_or_lt with e|lt
    · rw [e]; exact c.2.2.1
    · exact (hi.lt lt le_rfl).trans c.2.2.1
  constructor
  · have sub : region f j (f (j+1)) ⊂ region f k (f (j+1)) := by
      constructor
      · intro p hp
        rw [mem_region] at hp ⊢
        exact ⟨hp.1,hp.2.1,by omega,hp.2.2.2⟩
      · intro h
        have hnew : (0,j+1) ∈ region f k (f (j+1)) := by
          rw [mem_region]
          simp only [c.1,zero_add]
          omega
        have := mem_region.mp (h hnew)
        dsimp at this
        omega
    exact (card_lt_card sub).trans_le (c.tight hj)
  · intro n hn
    have sub : region f k n ⊆ region f j n := by
      intro p hp
      rw [mem_region] at hp ⊢
      have hh : p.2 ≤ j := by
        by_contra! h
        rcases (show j+1 ≤ p.2 from h).eq_or_lt with e|lt
        · rw [e] at hn; omega
        · have := hi.lt lt hp.2.2.1
          omega
      exact ⟨hp.1,hp.2.1,hh,hp.2.2.2⟩
    exact (c.cover (hn.trans endlt)).trans (card_le_card sub)

end Erdos954.Max.Pack

namespace Erdos954.Max.Pack
open Finset
set_option maxHeartbeats 850000
variable {f : ℕ → ℕ} {k w N : ℕ}

def shift (w s x : ℕ) := x <<< ((w+1)*s)
theorem shift_eq (w s x : ℕ) : shift w s x = (base w)^s * x := by
  rw [shift,Nat.shiftLeft_eq,Nat.pow_mul,mul_comm,base]

/-- Divide and conquer. Each subblock is shifted down by its first degree.
At depth zero revert to a linear sum, so fuel need not be trusted. -/
def chunk (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,i,L => poly (base w) (fun j => f (i+j)-f i) L
  | d+1,i,L =>
    if L ≤ 1 then L else
    let r := L/2
    chunk w f d i r + shift w (f (i+r)-f i) (chunk w f d (i+r) (L-r))

theorem chunk_sum (h : Increasing f k) (w d i L : ℕ) (hl : i+L ≤ k+1) :
    (base w)^(f i) * chunk w f d i L =
    ∑ j ∈ range L, (base w)^(f (i+j)) := by
  have mono : ∀ j < L, f i ≤ f (i+j) := by
    intro j hj
    by_cases hz : j = 0
    · simp [hz]
    · exact (h.lt (show i < i+j by omega) (by omega)).le
  induction d generalizing i L with
  | zero =>
    rw [chunk,poly_sum,mul_sum]
    exact sum_congr rfl fun j hj => by
      rw [← pow_add,Nat.add_sub_of_le (mono j (mem_range.mp hj))]
  | succ d ih =>
    rw [chunk]
    split
    · have hL : L = 0 ∨ L = 1 := by omega
      rcases hL with rfl|rfl <;> simp
    · let r := L/2
      have hr : r < L := by unfold r; omega
      change (base w)^(f i) * (chunk w f d i r +
        shift w (f (i+r) - f i) (chunk w f d (i+r) (L-r))) = _
      rw [mul_add,shift_eq,← mul_assoc,← pow_add,Nat.add_sub_of_le (mono _ hr)]
      have hsum := sum_range_add (fun j => (base w)^(f (i+j))) r (L-r)
      rw [Nat.add_sub_of_le hr.le] at hsum
      rw [hsum,ih i r (by omega) (fun j hj => mono j (by omega)),
        ih (i+r) (L-r) (by omega) (by
          intro j hj
          by_cases h0 : j = 0
          · simp [h0]
          exact (h.lt (by omega) (by omega)).le)]
      simp only [add_assoc]

def series (w : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  chunk w f 16 0 (k+1)

theorem series_eq (h : Increasing f k) (hz : f 0 = 0) (w : ℕ) :
    series w f k = poly (base w) f (k+1) := by
  rw [series,poly_sum]
  simpa [hz] using (chunk_sum h w 16 0 (k+1) (by omega))

def rep (w N : ℕ) := (shift w N 1 - 1)/(base w - 1)
theorem rep_eq (w N : ℕ) : rep w N = geo (base w) N := by
  simp [rep,shift_eq,geo]

/-- Multiplication by a repunit requires one shift and a division by a
single-word number, irrespective of how many digits are checked. -/
def spread (w N x : ℕ) := (shift w N x - x)/(base w - 1)
theorem spread_eq (w N x : ℕ) : spread w N x = x * geo (base w) N := by
  rw [spread,shift_eq,← geo_mul (base_gt w),add_mul,one_mul,Nat.add_sub_cancel,
    mul_assoc,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt (base_gt w)),mul_comm]

def quick (w N X Y T : ℕ) : Prop :=
  (((2^w * rep w N + X + shift w N Y - Y) >>> w) &&& T) = T

instance (w N X Y T : ℕ) : Decidable (quick w N X Y T) := by unfold quick; infer_instance

def Fast (f : ℕ → ℕ) (k w N : ℕ) : Prop :=
  f 0 = 0 ∧ Increasing f k ∧ f k < N ∧ (k+1)*(k+2) < 2^w ∧ 2*N < 2^w ∧
  let p := series w f k
  let a := spread w N (p*p + series w (fun i => f i + f i) k)
  let d := 2 * spread w N (rep w N)
  quick w N a d (rep w N) ∧ quick w N d a p

instance (f : ℕ → ℕ) (k w N : ℕ) : Decidable (Fast f k w N) := by
  unfold Fast
  infer_instance

theorem Fast.check (v : Fast f k w N) : Check f k w N := by
  obtain ⟨hz,inc,hn,hk,hw,hh⟩ := v
  have hd : Increasing (fun i => f i + f i) k :=
    fun i hi => Nat.add_lt_add (inc i hi) (inc i hi)
  refine ⟨hz,inc,hn,hk,hw,?_⟩
  simp only [quick,series_eq inc hz,series_eq hd (by simp [hz]),spread_eq,rep_eq,shift_eq] at hh
  exact hh

end Erdos954.Max.Pack
