module

public import Erdos954.Geometry

@[expose] public section

set_option autoImplicit false

/-! Integer implementation of the box tests and proof of coverage.
The binary encoding supplies only witnesses. The decoder always checks
both children of a split.

Coordinates and price parameters are in millionths. The
auxiliary allowance u is in units of 1/(2·10²¹). Denominators are cleared before
evaluation. Soundness of each test is proved over the reals below. -/
namespace Erdos954.Max.Band

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

noncomputable def val (n : ℕ) : ℝ := n/1000000
noncomputable def tiny (n : ℕ) : ℝ := n/2000000000000000000000

theorem val_nn (n : ℕ) : 0 ≤ val n := by unfold val; positivity

theorem val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b := by
  unfold val; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

private theorem test_le {a b : ℕ} (h : decide (a ≤ b) = true) : (a:ℝ) ≤ b := by
  exact_mod_cast of_decide_eq_true h

private theorem test_lt {a b : ℕ} (h : decide (a < b) = true) : (a:ℝ) < b := by
  exact_mod_cast of_decide_eq_true h

private theorem test_eq {a b : ℕ} (h : decide (a = b) = true) : (a:ℝ) = b := by
  exact_mod_cast of_decide_eq_true h

-- Cast a successful integer comparison to ℝ and cancel the scale factors.
local macro "transfer " h:ident : tactic => `(tactic| (
  first | have H := test_le $h | have H := test_lt $h | have H := test_eq $h
  try simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero] at H
  try rw [Nat.cast_succ] at H
  try simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero] at H
  try unfold val
  try unfold tiny
  linarith only [H]))

def middleTest (x X E f : ℕ) : Bool :=
  decide (1000*(2613000*f+36000000+2*x*E+f^2+E^2)+(X+300000)*(X+E) <
    2000*(x*f+f*E))

def exclude (x X E A f F : ℕ) : Bool :=
  decide (1000000*(4*X*(E+A)+2*(E+A)^2) < 2024929000000000000+24929*x^2) ||
  (decide (E < f) && (decide (2000000*((x+E)^2+f^2)+2024929000000000000 <
    2024929*x^2+4000000*(x+E)*f) || (middleTest x X E f && middleTest x X E F)))

theorem exclude_sound (x X E A f F : ℕ) (h : exclude x X E A f F = true) :
    Impossible (val x) (val X) (val E) (val A) (val f) (val F) := by
  simp only [exclude,middleTest,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h|⟨he,h|⟨h₁,h₂⟩⟩
  · left; transfer h
  · right; exact ⟨by transfer he,.inl (by transfer h)⟩
  · right; exact ⟨by transfer he,.inr ⟨by transfer h₁,by transfer h₂⟩⟩

/-- B = (U−V)/10¹², the two slopes G,C are in billionths. -/
def coneTest (x X L t U V G C s : ℕ) : Bool :=
  let H := 4*t^2+2*x*X
  let J := 8000000*L+x^2+X^2
  decide (8000000*(U^2+V^2)+G^2*J+C^2*H ≤ 16000000*U*V+G^2*H+C^2*J) ||
    (decide (1000*U*C+C^2*s ≤ G^2*s+1000*V*C) &&
     decide (8*((1000*U+C*s)^2+(1000*V)^2)+G^2*J ≤
        G^2*(H+8*s^2)+16000*V*(1000*U+C*s)))

theorem cone_sound (x X L t U V G C s : ℕ) (h : coneTest x X L t U V G C s = true) :
    Cone (((U:ℝ)-V)/1000000000000) (G/1000000000) (C/1000000000)
      (base (val x) (val X) (val L) (val t)) (val s) := by
  simp only [coneTest,Bool.or_eq_true,Bool.and_eq_true] at h
  unfold base
  rcases h with h|⟨ha,hb⟩
  · left; transfer h
  · right; exact ⟨by transfer ha,by transfer hb⟩

def capsTest (x X L U V G C s : ℕ) : Bool :=
  coneTest x X L x (1000000*x+U) V G C s &&
  coneTest x X L X (1000000*X+U) V G C s

theorem caps_sound (x X L U V G C s : ℕ) (h : capsTest x X L U V G C s = true) :
    Caps (val x) (val X) (val L) (G/1000000000) (C/1000000000)
      (((U:ℝ)-V)/1000000000000) (val s) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · rw [show val x+((U:ℝ)-V)/1000000000000 = (((1000000*x+U:ℕ):ℝ)-V)/1000000000000 by
      unfold val; push_cast; ring]
    exact cone_sound _ _ _ _ _ _ _ _ _ ha
  · rw [show val X+((U:ℝ)-V)/1000000000000 = (((1000000*X+U:ℕ):ℝ)-V)/1000000000000 by
      unfold val; push_cast; ring]
    exact cone_sound _ _ _ _ _ _ _ _ _ hb

def rowTest (x X E A f c d k L s r : ℕ) : Bool :=
  let G := 1423*(1000000+d)
  let C := 1847*c
  let B := 1000000*E+d*k
  decide (c = 0) ||
    (decide (C^2 < G^2) &&
    (decide (r = 0) || decide (r^2+1500000000000 ≤ 1000000*L)) &&
    (decide (s = 0) || decide (s^2+1000000000000 ≤ 1000000*L) ||
      (decide (2*(G*A)^2+2000000000000000000*1411344^2 ≤ 1000000*1411344^2*x^2) &&
       decide (1411344*(s^2+1000000000000) ≤ 1000000*A^2+1411344000000*L))) &&
    capsTest x X L B (1188000000000+1000000*f) G C 0 &&
    capsTest x X L B 1188000000000 G C r &&
    capsTest x X L (B+1000000*A) 1188000000000 G C s)

theorem row_sound (x X E A f c d k L s r : ℕ) (h : rowTest x X E A f c d k L s r = true) :
    RowCaps (val x) (val X) (val E) (val A) (val f) (val c) (val d)
      (val k) (val L) (val s) (val r) := by
  simp only [rowTest,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h|⟨⟨⟨⟨⟨hd,hr⟩,hs⟩,h₁⟩,h₂⟩,h₃⟩
  · left; transfer h
  right
  refine ⟨by transfer hd,?_,?_,?_,?_,?_⟩
  · rcases hr with h|h
    · left; transfer h
    · right; transfer h
  · rcases hs with (h|h)|⟨ha,hb⟩
    · left; transfer h
    · right; left; transfer h
    · right; right; exact ⟨by transfer ha,by transfer hb⟩
  · have hb := caps_sound _ _ _ _ _ _ _ _ h₁
    unfold val at hb ⊢
    push_cast at hb
    convert hb using 1 <;> ring
  · have hb := caps_sound _ _ _ _ _ _ _ _ h₂
    unfold val at hb ⊢
    push_cast at hb
    convert hb using 1 <;> ring
  · have hb := caps_sound _ _ _ _ _ _ _ _ h₃
    unfold val at hb ⊢
    push_cast at hb
    convert hb using 1 <;> ring

def cornerTest (x X e E y j i c d k L l p F f u : ℕ) : Bool :=
  let B := 1188000000000
  decide (
    5335200000000000000000000 + 6*d*(1188*k)^2 + 864000000000000*(c+d)
    + 12000000*d*y^2 + 24000*(B*847*y+d*k*1000*j)
    + 12000000*c*(2*y*j+j^2) + 12000*u
    + 12000000000000*i^2 + 24000000*i*(l*(y+j)+(1000000+d)*F+d*k+500*(y+300000))
    + 1000000000000*(X^2+x^2) + 3000000*d*(E^2+e^2)
    <
    12000000*c*(2000000*L+f^2) + 4000000000000*y^2 + 28000000000000000000000000
    + 24000*(d*k*847*y+B*1000*j) + 12000000*d*(2*y*j+j^2)
    + 24000000*i*(d*(y+j)+l*F+p*1000000+B)
    + 2000000000000*X*x + 6000000*d*E*e)

theorem corner_sound (x X e E y j i c d k L l p F f u : ℕ)
    (h : cornerTest x X e E y j i c d k L l p F f u = true) :
    loss (val y) (val j) (val i) (val c) (val d) (val k) (val L) (val l) (val p) (val F)
      (val f) (tiny u) + slack (val x) (val X) (val e) (val E) (val d) < 0 := by
  unfold cornerTest at h
  unfold loss slack
  transfer h

def vertices (x X e E a A c d k L l p P F f u : ℕ) : Bool :=
  let h := fun y w j i => cornerTest x X e E y j i c d k L l w F f u
  (h x p e a && h x p e A) && (h x p E a && h x p E A) &&
    ((h X P e a && h X P e A) && (h X P E a && h X P E A))

theorem vertices_sound (x X e E a A c d k L l p P F f u : ℕ)
    (h : vertices x X e E a A c d k L l p P F f u = true) :
    Corners (val x) (val X) (val e) (val E) (val a) (val A) (val c) (val d) (val k)
      (val L) (val l) (val p) (val P) (val F) (val f) (tiny u) := by
  simp only [vertices,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,⟨⟨h₅,h₆⟩,⟨h₇,h₈⟩⟩⟩ := h
  rintro y w (⟨rfl,rfl⟩|⟨rfl,rfl⟩) j (rfl|rfl) i (rfl|rfl) <;> apply corner_sound <;> assumption

def penaltyTest (x X L t l c p : ℕ) : Bool :=
  let H := 4*t^2+2*x*X
  let J := 8000000*L+x^2+X^2
  decide (8000000000000000000*p^2+(1423*l)^2*J+(1847*c)^2*H ≤
    (1423*l)^2*H+(1847*c)^2*J)

theorem penalty_sound (x X L t l c p : ℕ) (h : penaltyTest x X L t l c p = true) :
    (val p)^2 ≤ ((1.423*val l)^2-(1.847*val c)^2)*base (val x) (val X) (val L) (val t) := by
  unfold penaltyTest at h
  unfold base
  transfer h

def check (x X e E a A f F c d k L l s r p P u : ℕ) : Bool :=
  decide (d*k ≤ 1188000000000) && decide (500000 ≤ L) &&
  decide (2000000000000+2000000*L ≤ x^2) && decide (l ≤ 1000000+d) &&
  decide ((1847*c)^2 ≤ (1423*l)^2) &&
  penaltyTest x X L x l c p && penaltyTest x X L X l c P &&
  decide (c*(X+E)*(X+300000) ≤ u+d*(X+E)*(X+300000)) &&
  rowTest x X E A f c d k L s r &&
    (if c*F+l*a ≤ (1000000+d)*a then vertices x X e E a A c d k L l p P F F u
     else vertices x X e E a A c d k L l p P F f u)

theorem check_sound (x X e E a A f F c d k L l s r p P u : ℕ)
    (h : check x X e E a A f F c d k L l s r p P u = true) :
    PriceOK (val x) (val X) (val e) (val E) (val a) (val A) (val f) (val F)
      (val c) (val d) (val k) (val L) (val l) (val s) (val r) (val p) (val P) (tiny u) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg,hl⟩,ht⟩,hk⟩,hd⟩,hp⟩,hP⟩,hu⟩,hr⟩,hv⟩ := h
  refine ⟨by transfer hg,by transfer hl,by transfer ht,by transfer hk,by transfer hd,
    penalty_sound _ _ _ _ _ _ _ hp,penalty_sound _ _ _ _ _ _ _ hP,by transfer hu,
    row_sound _ _ _ _ _ _ _ _ _ _ _ hr,?_⟩
  split at hv
  · rename_i h
    right
    have hh := decide_eq_true h
    exact ⟨by transfer hh,vertices_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv⟩
  · left; exact vertices_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv

end Erdos954.Max.Band

namespace Erdos954.Max.Band

set_option maxHeartbeats 1500000

structure Region where
  x : ℕ
  X : ℕ
  e : ℕ
  E : ℕ
  a : ℕ
  A : ℕ
  f : ℕ
  F : ℕ

/-- Both children include the dividing hyperplane. -/
def lower (b : Region) (i : ℕ) : Region :=
  if i = 1 then {b with X := (b.x+b.X)/2}
  else if i = 2 then {b with E := (b.e+b.E)/2}
  else if i = 3 then {b with A := (b.a+b.A)/2}
  else {b with F := (b.f+b.F)/2}

def upper (b : Region) (i : ℕ) : Region :=
  if i = 1 then {b with x := (b.x+b.X)/2}
  else if i = 2 then {b with e := (b.e+b.E)/2}
  else if i = 3 then {b with a := (b.a+b.A)/2}
  else {b with f := (b.f+b.F)/2}

def Ready (b : Region) : Prop :=
  ∀ z j i v : ℝ, Feasible z j i v → val b.x ≤ z → z ≤ val b.X →
    val b.e ≤ j → j ≤ val b.E → val b.a ≤ i → i ≤ val b.A →
    val b.f ≤ v → v ≤ val b.F → Covered z j i v

theorem join {b : Region} (t : ℕ) (hl : Ready (lower b t)) (hr : Ready (upper b t)) :
    Ready b := by
  intro z j i v h xl xu el eu al au fl fu
  unfold lower at hl
  unfold upper at hr
  by_cases h₁ : t = 1
  · rw [ite_eq_left h₁] at hl hr
    rcases le_total z (val ((b.x+b.X)/2)) with u|u
    · exact hl z j i v h xl u el eu al au fl fu
    · exact hr z j i v h u xu el eu al au fl fu
  rw [ite_eq_right h₁] at hl hr
  by_cases h₂ : t = 2
  · rw [ite_eq_left h₂] at hl hr
    rcases le_total j (val ((b.e+b.E)/2)) with u|u
    · exact hl z j i v h xl xu el u al au fl fu
    · exact hr z j i v h xl xu u eu al au fl fu
  rw [ite_eq_right h₂] at hl hr
  by_cases h₃ : t = 3
  · rw [ite_eq_left h₃] at hl hr
    rcases le_total i (val ((b.a+b.A)/2)) with u|u
    · exact hl z j i v h xl xu el eu al u fl fu
    · exact hr z j i v h xl xu el eu u au fl fu
  rw [ite_eq_right h₃] at hl hr
  rcases le_total v (val ((b.f+b.F)/2)) with u|u
  · exact hl z j i v h xl xu el eu al au fl u
  · exact hr z j i v h xl xu el eu al au u fu

/-- Low three bits are the tag. A price leaf stores c,d,k,L,l,s,r,p,P
in this order, starting at bit three. -/
def word (z i : ℕ) : ℕ := (z >>> (3+23*i)) % 8388608

def leaf (b : Region) (z : ℕ) : Bool :=
  let c := word z 0
  let d := word z 1
  decide (1760000 ≤ b.x) &&
    (if z%8 = 0 then exclude b.x b.X b.E b.A b.f b.F
     else check b.x b.X b.e b.E b.a b.A b.f b.F c d
       (word z 2) (word z 3) (word z 4) (word z 5) (word z 6) (word z 7) (word z 8)
       ((c-d)*(b.X+b.E)*(b.X+300000)))

theorem leaf_sound (b : Region) (z : ℕ) (h : leaf b z = true) : Ready b := by
  intro y j i v h₀ xl xu el eu al au fl fu
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  have hx : 1.76 ≤ val b.x := by
    have hu := val_mono (of_decide_eq_true hl)
    exact le_trans (by norm_num [val] : (1.76:ℝ) ≤ val 1760000) hu
  split at hr
  · exact ((exclude_sound _ _ _ _ _ _ hr).elim hx h₀ xl xu eu au fl fu).elim
  · exact (check_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr).cover
      hx h₀ xl xu el eu al au fl fu (val_nn _) (val_nn _) (val_nn _)
      (val_nn _) (val_nn _) (val_nn _) (by unfold tiny; positivity) (val_nn _)

/-- Tags 1–4 bisect x,e,a,f, respectively. A split stores the size
of the left subtree in the next 22 bits, followed by both subtrees.
Tag 0 discards an impossible region. Other tags require nine witnesses. -/
def verify : ℕ → Region → ℕ → Bool
  | 0, _, _ => false
  | depth+1, b, z =>
    let t := z%8
    if 1 ≤ t ∧ t ≤ 4 then
      let n := (z >>> 3) % 4194304
      verify depth (lower b t) ((z >>> 25) % (1 <<< n)) &&
      verify depth (upper b t) (z >>> (25+n))
    else leaf b z

theorem verify_sound (depth : ℕ) (b : Region) (z : ℕ)
    (h : verify depth b z = true) : Ready b := by
  induction depth generalizing b z with
  | zero => simp [verify] at h
  | succ depth ih =>
    rw [verify] at h
    dsimp only at h
    split at h
    · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      exact join _ (ih _ _ h₁) (ih _ _ h₂)
    · exact leaf_sound _ _ h

def initial : Region := ⟨1760000,5800000,0,2000000,0,841000,0,841000⟩

theorem initial_sound (h : Ready initial) (x e a f : ℝ) (hp : Feasible x e a f) :
    Covered x e a f := by
  apply h _ _ _ _ hp <;> norm_num [initial,val] <;>
    linarith only [hp.xl,hp.xu,hp.el,hp.eu,hp.al,hp.au,hp.fl,hp.fu]

end Erdos954.Max.Band
