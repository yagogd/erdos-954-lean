module

public import Erdos954.Bounds

@[expose] public section

set_option autoImplicit false

/-! Real inequalities for a box of normalized parameters.
Lengths are divided by s and counts by √s. A feasible point in a
certified box admits a common estimate for all rows. -/
namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

/-- Necessary conditions on the three half-height counts from Frame.
The last inequality also uses the count of pairs below the middle height. -/
structure Feasible (x e a f : ℝ) : Prop where
  xl : 1.76 ≤ x
  xu : x ≤ 5.8
  el : 0 ≤ e
  eu : e ≤ 2
  al : 0 ≤ a
  au : a ≤ 0.841
  fl : 0 ≤ f
  fu : f ≤ 0.841
  big : 1.423^2*(x^2+1) ≤ 2*(x+e+a)^2
  small : 1.423^2*(x^2-1) ≤ 2*(x+e-f)^2
  middle : x^2 ≤ (x+e-f)^2+2.613*f+0.001*(x+0.3)*(x+e)+0.006^2

/-- Upper bound on the normalized excess over 7n/6. The term 0.2223
pays for short rows. In a box, F and f are upper and lower bounds on the
third deviation. The allowance u covers a linear rounding error. -/
def loss (x e a c d k L l p F f u : ℝ) : ℝ :=
  0.2223 + d*(1.188*k)^2/4 + (c+d)*0.006^2 - c*(L+f^2/2)
  + (d/2-1/6)*x^2 - 7/6 + (1.188-d*k)*(0.847*x-e)
  + (c-d)*(x*e+e^2/2) + u
  + a*(a/2+(l-d)*(x+e)+(1+d-l)*F-p-(1.188-d*k)+0.0005*(x+0.3))

/-- A sufficient condition for the two groups of rows. The last condition
is needed only when a row has positive cost at the earlier cut. -/
structure Works (x e a f c d k L l p u : ℝ) : Prop where
  cp : 0 ≤ c
  dp : 0 ≤ d
  kp : 0 ≤ k
  gp : 0 ≤ 1.188-d*k
  ll : 0.5 ≤ L
  hh : 1 ≤ x^2/2-L
  lp : 0 ≤ l
  lu : l ≤ 1+d
  pn : 0 ≤ p
  ds : (1.847*c)^2 ≤ (1.423*l)^2
  ps : p^2 ≤ ((1.423*l)^2-(1.847*c)^2)*(x^2/2-L)
  up : 0 ≤ u
  ub : (c-d)*(x+e)*(x+0.3)*0.0005 ≤ u
  total : loss x e a c d k L l p f f u < 0
  row : c = 0 ∨ ∀ t J : ℝ, x^2/2-L ≤ t → J ≤ x+e+a →
    (x+e-f < J → x^2/2-1.5 ≤ t) →
    (x+e < J → (J-(x+e))^2 ≤ 1.188^2*(t+1-x^2/2)) →
    J+1.847*c*Real.sqrt (t-(x^2/2-L)) ≤
      1.423*(1+d)*Real.sqrt t+(1.188-d*k)

def Covered (x e a f : ℝ) : Prop :=
  ∃ c d k L l p u, Works x e a f c d k L l p u

/-- Completing the square, with a second branch for a lower cutoff on v. -/
def Cone (B G C h s : ℝ) : Prop :=
  B^2 ≤ (G^2-C^2)*h ∨
    (B*C ≤ (G^2-C^2)*s ∧ (B+C*s)^2 ≤ G^2*(h+s^2))

theorem cone_bound {B G C h s v : ℝ} (hb : Cone B G C h s)
    (hd : C^2 < G^2) (hv : s ≤ v) :
    (B+C*v)^2 ≤ G^2*(h+v^2) := by
  rcases hb with hb|⟨h₁,h₂⟩
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg G),
      sq_nonneg ((G^2-C^2)*v-B*C)]
  · linarith only [h₂,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h₁),
      mul_nonneg (sub_nonneg.mpr hd.le) (sq_nonneg (v-s))]

def base (x X L t : ℝ) : ℝ := t^2/2-L-(X-x)^2/8

def Caps (x X L G C b s : ℝ) : Prop :=
  Cone (x+b) G C (base x X L x) s ∧ Cone (X+b) G C (base x X L X) s

/-- The width correction makes the two endpoint tests valid throughout
the interval. This also handles a change of cone branch inside the box. -/
theorem Caps.apply {x X L G C b s z t : ℝ} (hc : Caps x X L G C b s)
    (hd : C^2 < G^2) (hg : 0 ≤ G) (hz : x ≤ z) (hu : z ≤ X)
    (ht : z^2/2-L ≤ t) (ht' : 0 ≤ t)
    (hv : s^2 ≤ t-(z^2/2-L)) :
    z+b+C*Real.sqrt (t-(z^2/2-L)) ≤ G*Real.sqrt t := by
  let v := Real.sqrt (t-(z^2/2-L))
  have vs : s ≤ v := Real.le_sqrt_of_sq_le hv
  have ve : v^2 = t-(z^2/2-L) := Real.sq_sqrt (sub_nonneg.mpr ht)
  have hl := cone_bound hc.1 hd vs
  have hr := cone_bound hc.2 hd vs
  unfold base at hl hr
  apply le_of_sq_le_sq _ (mul_nonneg hg (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt ht']
  change (z+b+C*v)^2 ≤ G^2*t
  rcases eq_or_lt_of_le (hz.trans hu) with he|he
  · have eq : z = x := by linarith
    subst z X
    linarith only [hl,congrArg (fun u => G^2*u) ve]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  have a := sub_nonneg.mpr hz
  have b' := sub_nonneg.mpr hu
  have w := sub_nonneg.mpr he.le
  linarith only [mul_le_mul_of_nonneg_left hl b',mul_le_mul_of_nonneg_left hr a,
    mul_nonneg w (mul_nonneg (sq_nonneg G) (sq_nonneg (2*z-x-X))),
    mul_nonneg w (mul_nonneg a b'),congrArg (fun u => (X-x)*G^2*u) ve]

/-- Raising the cap by A-η permits moving the argument of the square
root to the right. -/
theorem shift {x t η A G : ℝ} (hz : 1.76 ≤ x)
    (hn : 0 ≤ η) (ha : η ≤ A) (hg : 0 ≤ G)
    (cond : (G*A)^2 ≤ (1.188^2)^2*(x^2/2-1))
    (lim : η^2 ≤ 1.188^2*(t+1-x^2/2)) :
    ∃ T, t ≤ T ∧ x^2/2-1+A^2*1000000/1411344 ≤ T ∧
      G*Real.sqrt T ≤ G*Real.sqrt t+(A-η) := by
  let T := t+(A^2-η^2)*1000000/1411344
  have ht : t ≤ T := by unfold T; linarith only [pow_le_pow_left₀ hn ha 2]
  have hx : 0 < x^2/2-1 := by nlinarith
  have hp : 0 < t := by linarith only [lim,hx,sq_nonneg η]
  refine ⟨T,ht,by unfold T; linarith only [lim],?_⟩
  have h₁ : G*A ≤ 1.188^2*Real.sqrt t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (1.188^2:ℝ),Real.sq_sqrt hp.le]
    linarith only [cond,lim,sq_nonneg η]
  have h₂ : G*η ≤ 1.188^2*Real.sqrt T := by
    exact (mul_le_mul_of_nonneg_left ha hg).trans
      (h₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by positivity)))
  have eq : 1.188^2*(Real.sqrt T-Real.sqrt t)*(Real.sqrt T+Real.sqrt t) =
      (A-η)*(A+η) := by
    have e₁ := Real.sq_sqrt (hp.le.trans ht)
    have e₂ := Real.sq_sqrt hp.le
    unfold T at *
    linarith only [e₁,e₂]
  apply le_of_mul_le_mul_right _ (show 0 < 1.188^2*(Real.sqrt T+Real.sqrt t) by positivity)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sub_nonneg.mpr ha),
    congrArg (fun u => G*u) eq]

end
end Erdos954.Max.Band

namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

/-- A box upper bound for the diagonal term. -/
def slack (x X e E d : ℝ) := (X-x)^2/24 + d*(E-e)^2/8

def Corners (x X e E a A c d k L l p P F f u : ℝ) : Prop :=
  ∀ y r : ℝ, (y=x ∧ r=p) ∨ (y=X ∧ r=P) →
    ∀ j : ℝ, j=e ∨ j=E → ∀ i : ℝ, i=a ∨ i=A →
      loss y j i c d k L l r F f u + slack x X e E d < 0

theorem interpolate {x X z v r s : ℝ} (hl : x ≤ z) (hu : z ≤ X)
    (lo : r < 0) (hi : s < 0) (eq : x = z → z = X → v ≤ r)
    (rel : (X-x)*v ≤ (X-z)*r+(z-x)*s) : v < 0 := by
  rcases eq_or_lt_of_le (hl.trans hu) with h|h
  · exact lt_of_le_of_lt (eq (by linarith) (by linarith)) lo
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr h.le)
  rcases eq_or_lt_of_le hl with h'|h'
  · linarith only [rel,mul_neg_of_pos_of_neg (sub_pos.mpr (show z < X by linarith)) lo,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hi.le]
  · linarith only [rel,mul_neg_of_pos_of_neg (sub_pos.mpr h') hi,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) lo.le]

theorem chord {x X z p P D L : ℝ} (hl : x ≤ z) (hu : z ≤ X)
    (hp : 0 ≤ p) (hP : 0 ≤ P) (hd : 0 ≤ D)
    (lo : p^2 ≤ D*base x X L x) (hi : P^2 ≤ D*base x X L X) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 ≤ D*(z^2/2-L) ∧ (X-x)*r = (X-z)*p+(z-x)*P ∧
      (x=z → z=X → r=p) := by
  unfold base at lo hi
  rcases eq_or_lt_of_le (hl.trans hu) with h|h
  · have eq : z = x := by linarith
    subst z X
    exact ⟨p,hp,by linarith only [lo],by ring,fun _ _ => rfl⟩
  have w := sub_pos.mpr h
  have a := sub_nonneg.mpr hl
  have b := sub_nonneg.mpr hu
  let r := ((X-z)*p+(z-x)*P)/(X-x)
  have he : (X-x)*r = (X-z)*p+(z-x)*P := mul_div_cancel₀ _ w.ne'
  refine ⟨r,by unfold r; positivity,?_,he,by intro h₁ h₂; linarith⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos w)
  rw [← mul_pow,he]
  linarith only [mul_le_mul_of_nonneg_left lo (mul_nonneg w.le b),
    mul_le_mul_of_nonneg_left hi (mul_nonneg w.le a),
    mul_nonneg (mul_nonneg a b) (sq_nonneg (p-P)),
    mul_nonneg (mul_nonneg hd (sq_nonneg (X-x))) (sq_nonneg (2*z-x-X))]

theorem Corners.inside {x X e E a A c d k L l p P F f u z j i : ℝ}
    (hc : Corners x X e E a A c d k L l p P F f u)
    (xl : x ≤ z) (xu : z ≤ X) (el : e ≤ j) (eu : j ≤ E) (al : a ≤ i) (au : i ≤ A)
    (cp : 0 ≤ c) (dp : 0 ≤ d) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hd : (1.847*c)^2 ≤ (1.423*l)^2)
    (lo : p^2 ≤ ((1.423*l)^2-(1.847*c)^2)*base x X L x)
    (hi : P^2 ≤ ((1.423*l)^2-(1.847*c)^2)*base x X L X) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 ≤ ((1.423*l)^2-(1.847*c)^2)*(z^2/2-L) ∧
     loss z j i c d k L l r F f u < 0 := by
  have ca : ∀ y r : ℝ, (y=x ∧ r=p) ∨ (y=X ∧ r=P) → ∀ v : ℝ, v=e ∨ v=E →
      loss y v i c d k L l r F f u + slack x X e E d < 0 := by
    intro y r h v hv
    apply interpolate al au (hc y r h v hv _ (.inl rfl)) (hc y r h v hv _ (.inr rfl))
    · intro he _; rw [he]
    unfold loss
    linarith only [mul_nonneg (sub_nonneg.mpr (al.trans au))
      (mul_nonneg (sub_nonneg.mpr al) (sub_nonneg.mpr au))]
  have ce : ∀ y r : ℝ, (y=x ∧ r=p) ∨ (y=X ∧ r=P) →
      loss y j i c d k L l r F f u + (X-x)^2/24 < 0 := by
    intro y r h
    apply interpolate el eu (ca y r h _ (.inl rfl)) (ca y r h _ (.inr rfl))
    · intro he _; rw [he]; unfold slack; linarith only [mul_nonneg dp (sq_nonneg (E-j))]
    unfold loss slack
    linarith only [mul_nonneg (sub_nonneg.mpr (el.trans eu))
      (mul_nonneg dp (sq_nonneg (2*j-e-E))),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (el.trans eu)) cp)
        (mul_nonneg (sub_nonneg.mpr el) (sub_nonneg.mpr eu))]
  obtain ⟨r,hr,hr',he,he'⟩ := chord xl xu hp hP (sub_nonneg.mpr hd) lo hi
  refine ⟨r,hr,hr',?_⟩
  apply interpolate xl xu (ce x p (.inl ⟨rfl,rfl⟩)) (ce X P (.inr ⟨rfl,rfl⟩))
  · intro h₁ h₂; rw [he' h₁ h₂,h₁]; linarith only [sq_nonneg (X-z)]
  unfold loss
  linarith only [mul_nonneg (sub_nonneg.mpr (xl.trans xu)) (sq_nonneg (2*z-x-X)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (xl.trans xu)) dp)
      (mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr xu)),congrArg (fun q => i*q) he]

end
end Erdos954.Max.Band

namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

/-- A row reaching the upper half of the new triangle has two possible
lower bounds on its height. The last one uses the local increment estimate. -/
def RowCaps (x X E A f c d k L s r : ℝ) : Prop :=
  let G := 1.423*(1+d)
  let C := 1.847*c
  let g := 1.188-d*k
  c = 0 ∨
    C^2 < G^2 ∧
    (r = 0 ∨ r^2+1.5 ≤ L) ∧
    (s = 0 ∨ s^2+1 ≤ L ∨
      ((G*A)^2 ≤ (1.188^2)^2*(x^2/2-1) ∧ 1.411344*(s^2+1-L) ≤ A^2)) ∧
    Caps x X L G C (E-f-g) 0 ∧ Caps x X L G C (E-g) r ∧ Caps x X L G C (E+A-g) s

theorem RowCaps.bound {x X E A f c d k L s r z j i v : ℝ}
    (hc : RowCaps x X E A f c d k L s r)
    (hz : 1.76 ≤ x) (xl : x ≤ z) (xu : z ≤ X) (eu : j ≤ E) (au : i ≤ A) (fl : f ≤ v)
    (cp : 0 ≤ c) (dp : 0 ≤ d) (hh : 1 ≤ z^2/2-L) :
    c = 0 ∨ ∀ t J : ℝ, z^2/2-L ≤ t → J ≤ z+j+i →
    (z+j-v < J → z^2/2-1.5 ≤ t) →
    (z+j < J → (J-(z+j))^2 ≤ 1.188^2*(t+1-z^2/2)) →
    J+1.847*c*Real.sqrt (t-(z^2/2-L)) ≤
      1.423*(1+d)*Real.sqrt t+(1.188-d*k) := by
  rcases hc with h|⟨hd,hr,hs,h₁,h₂,h₃⟩
  · exact .inl h
  right
  intro t J ht hu hm hp
  have hg : 0 ≤ 1.423*(1+d) := by positivity
  have ht' : 0 ≤ t := by linarith only [hh,ht]
  rcases le_or_gt J (z+j-v) with hj|hj
  · have hb := h₁.apply hd hg xl xu ht ht' (by linarith only [ht])
    linarith only [hj,hb,eu,fl]
  rcases le_or_gt J (z+j) with hq|hq
  · have hv : r^2 ≤ t-(z^2/2-L) := by
      rcases hr with h|h
      · rw [h]; linarith only [ht]
      · linarith only [h,hm hj]
    linarith only [h₂.apply hd hg xl xu ht ht' hv,eu,hq]
  have alt : ∃ T, t ≤ T ∧ s^2 ≤ T-(z^2/2-L) ∧
      1.423*(1+d)*Real.sqrt T ≤ 1.423*(1+d)*Real.sqrt t+(A-(J-(z+j))) := by
    rcases hs with h|h|⟨h,h'⟩
    · exact ⟨t,le_rfl,by rw [h]; linarith only [ht],by linarith only [hu,au]⟩
    · exact ⟨t,le_rfl,by linarith only [h,hp hq,sq_nonneg (J-(z+j))],
        by linarith only [hu,au]⟩
    · have h₀ : (1.423*(1+d)*A)^2 ≤ (1.188^2)^2*(z^2/2-1) := by
        linarith only [h,pow_le_pow_left₀ (show 0 ≤ x by linarith only [hz]) xl 2]
      obtain ⟨T,htT,hT,he⟩ := shift (hz.trans xl) (sub_nonneg.mpr hq.le)
        (show J-(z+j) ≤ A by linarith only [hu,au]) hg h₀ (hp hq)
      exact ⟨T,htT,by linarith only [h',hT],he⟩
  obtain ⟨T,htT,hT,he⟩ := alt
  have hb := h₃.apply hd hg xl xu (ht.trans htT) (ht'.trans htT) hT
  have hw := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (show t-(z^2/2-L) ≤ T-(z^2/2-L) by linarith only [htT])) (show 0 ≤ 1.847*c by positivity)
  linarith only [hb,he,hw,eu]

def Impossible (x X E A f F : ℝ) : Prop :=
  4*X*(E+A)+2*(E+A)^2 < 1.423^2+(1.423^2-2)*x^2 ∨
  (E < f ∧ (2*(x+E-f)^2 < 1.423^2*(x^2-1) ∨
    (2*x*(f-E)-(f-E)^2 > 2.613*f+0.001*(X+0.3)*(X+E)+0.006^2 ∧
     2*x*(F-E)-(F-E)^2 > 2.613*F+0.001*(X+0.3)*(X+E)+0.006^2)))

theorem Impossible.elim {x X E A f F z j i v : ℝ}
    (h : Impossible x X E A f F) (hz : 1.76 ≤ x) (h₀ : Feasible z j i v)
    (xl : x ≤ z) (xu : z ≤ X) (eu : j ≤ E) (au : i ≤ A) (fl : f ≤ v) (fu : v ≤ F) :
    False := by
  have xp : 0 ≤ x := by linarith only [hz]
  have zp := xp.trans xl
  have ep := h₀.el
  have ap := h₀.al
  have vn := h₀.fu
  have h₁ : 0 ≤ z+j-v := by linarith only [vn,hz,xl,ep]
  rcases h with h|⟨hef,h⟩
  · have hp : z+j+i ≤ z+E+A := by linarith only [eu,au]
    linarith only [h,h₀.big,pow_le_pow_left₀ xp xl 2,pow_le_pow_left₀
      (show 0 ≤ z+j+i by positivity) hp 2,
      mul_le_mul_of_nonneg_right xu (add_nonneg (ep.trans eu) (ap.trans au))]
  rcases h with h|⟨h,h'⟩
  · have hl : z+j-v ≤ z+E-f := by linarith only [eu,fl]
    linarith only [h,h₀.small,pow_le_pow_left₀ h₁ hl 2,
      mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr hef.le),pow_le_pow_left₀ xp xl 2]
  have hv : 2*x*(v-E)-(v-E)^2 > 2.613*v+0.001*(X+0.3)*(X+E)+0.006^2 := by
    let g := fun t => 2.613*t+0.001*(X+0.3)*(X+E)+0.006^2-(2*x*(t-E)-(t-E)^2)
    have hg : g v < 0 := by
      apply interpolate fl fu (show g f < 0 from sub_neg.mpr h) (show g F < 0 from sub_neg.mpr h')
      · intro he _; rw [he]
      unfold g
      linarith only [mul_nonneg (sub_nonneg.mpr (fl.trans fu))
        (mul_nonneg (sub_nonneg.mpr fl) (sub_nonneg.mpr fu))]
    exact sub_neg.mp hg
  have hq : (z+0.3)*(z+j) ≤ (X+0.3)*(X+E) := by
    exact mul_le_mul (by linarith only [xu]) (add_le_add xu eu) (add_nonneg zp ep)
      (by linarith only [zp,xu])
  linarith only [hv,h₀.middle,hq,pow_le_pow_left₀ h₁
    (show z+j-v ≤ z+E-v by linarith only [eu]) 2,
    mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr (hef.le.trans fl)),xu,eu]

/-- The non-strict inequalities support tangencies at a boundary of a box. -/
def PriceOK (x X e E a A f F c d k L l s r p P u : ℝ) : Prop :=
  d*k ≤ 1.188 ∧ 0.5 ≤ L ∧ 1 ≤ x^2/2-L ∧ l ≤ 1+d ∧
  (1.847*c)^2 ≤ (1.423*l)^2 ∧
  p^2 ≤ ((1.423*l)^2-(1.847*c)^2)*base x X L x ∧
  P^2 ≤ ((1.423*l)^2-(1.847*c)^2)*base x X L X ∧
  (c-d)*(X+E)*(X+0.3)*0.0005 ≤ u ∧
  RowCaps x X E A f c d k L s r ∧
  (Corners x X e E a A c d k L l p P F f u ∨
    (c*F+l*a ≤ (1+d)*a ∧ Corners x X e E a A c d k L l p P F F u))

theorem PriceOK.cover {x X e E a A f F c d k L l s r p P u z j i v : ℝ}
    (h : PriceOK x X e E a A f F c d k L l s r p P u)
    (hz : 1.76 ≤ x) (h₀ : Feasible z j i v)
    (xl : x ≤ z) (xu : z ≤ X) (el : e ≤ j) (eu : j ≤ E) (al : a ≤ i) (au : i ≤ A)
    (fl : f ≤ v) (fu : v ≤ F) (cp : 0 ≤ c) (dp : 0 ≤ d) (kp : 0 ≤ k)
    (lp : 0 ≤ l) (pp : 0 ≤ p) (pP : 0 ≤ P) (up : 0 ≤ u) (fp : 0 ≤ f) :
    Covered z j i v := by
  obtain ⟨gp,ll,ht,lu,ds,ps,ps',ub,rows,corn⟩ := h
  have hh : 1 ≤ z^2/2-L := by
    linarith only [ht,pow_le_pow_left₀ (show 0 ≤ x by linarith only [hz]) xl 2]
  -- If the quadratic is increasing in v, use its value at F.
  obtain ⟨t,ct,save⟩ : ∃ t, Corners x X e E a A c d k L l p P F t u ∧
      i*(1+d-l)*v-c*v^2/2 ≤ i*(1+d-l)*F-c*t^2/2 := by
    rcases corn with h|⟨hc,h⟩
    · refine ⟨f,h,?_⟩
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ fp fl 2) cp,
        mul_nonneg (mul_nonneg h₀.al (sub_nonneg.mpr lu)) (sub_nonneg.mpr fu)]
    · refine ⟨F,h,?_⟩
      have hh' : c*F ≤ i*(1+d-l) := by
        linarith only [hc,mul_le_mul_of_nonneg_right al (sub_nonneg.mpr lu)]
      linarith only [mul_nonneg (sub_nonneg.mpr hh') (sub_nonneg.mpr fu),
        mul_nonneg cp (sq_nonneg (F-v))]
  obtain ⟨w,wp,ws,hl⟩ := ct.inside xl xu el eu al au cp dp pp pP ds ps ps'
  refine ⟨c,d,k,L,l,w,u,cp,dp,kp,sub_nonneg.mpr gp,ll,hh,lp,lu,wp,ds,ws,up,?_,?_,
    rows.bound hz xl xu eu au fl cp dp hh⟩
  · have hq : 0 ≤ z+j := by linarith only [hz,xl,h₀.el]
    have hz' : 0 ≤ z+0.3 := by linarith only [hz,xl]
    rcases le_total d c with hd|hd
    · have h₁ : (z+j)*(z+0.3) ≤ (X+E)*(X+0.3) :=
        mul_le_mul (add_le_add xu eu) (by linarith only [xu]) hz' (hq.trans (add_le_add xu eu))
      linarith only [ub,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd)]
    · linarith only [up,mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) hq) hz']
  · unfold loss at hl ⊢
    linarith only [hl,save]

end
end Erdos954.Max.Band
