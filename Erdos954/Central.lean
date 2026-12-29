module

public import Erdos954.Rows
public import Erdos954.Certificate

@[expose] public section

set_option autoImplicit false

/-! Sum over the two groups of rows, apply the checked box estimate,
and combine the strict bound with the exterior and prefix results. -/

namespace Erdos954.Max.Band
open Finset
noncomputable section
set_option maxHeartbeats 2500000

def rows (U : ℝ) (y : ℕ) := ∑ i ∈ recent y, N U (y-rosen i)

theorem rows_eq {U : ℝ} (hu : 0 < U) (y : ℕ) :
    (solutionCount y:ℝ)/U^2 =
      (N U (y/2))^2/2+N U (y/2)*(1/U)/2-(1/U)^2+rows U y/U := by
  have hh : 2*((solutionCount y:ℝ)+1) =
      (F (y/2):ℝ)*((F (y/2):ℝ)+1)+2*(cost y (recent y):ℝ) := by
    exact_mod_cast half_split y
  have hc : rows U y*U = cost y (recent y) := by
    simp only [rows,sum_mul,N_mul hu,cost,Nat.cast_sum]
  unfold N
  field_simp
  linarith only [hh,hc]

variable {n y s : ℕ} {U x e a f c d k L l p u : ℝ}

theorem Frame.contact {j : ℕ} (h : Frame n (rosen j) s U x e a f) :
    rows U (rosen j)/U = x^2+(1/U)^2-(x+e)^2/2-(x+e)*(1/U)/2 := by
  have hh := rows_eq h.pos (rosen j)
  rw [pin,h.q,← h.xy,mul_div_cancel_right₀ _ (sq_pos_of_pos h.pos).ne'] at hh
  linarith only [hh]

theorem Frame.cards {j : ℕ} (h : Frame n (rosen j) s U x e a f) (last' : LastAt n j) :
    ((recent (rosen j) \ recent n).card:ℝ) = a*U ∧
    ((recent n).card:ℝ) ≤ (0.847*x-e-a)*U := by
  let y := rosen j
  have h₁ : ((recent y).card:ℝ) + F (y/2) = F y := by exact_mod_cast card_recent y
  have h₂ : ((recent n).card:ℝ) + F (n/2) = F y := by
    exact_mod_cast (card_recent n).trans (show F n = F y from congrArg Finset.card (same_indices last'))
  have h₃ : ((recent y \ recent n).card:ℝ) + (recent n).card = (recent y).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (recent_subset last')
  have h₄ : (F (y/2):ℝ) = (x+e)*U := (N_mul h.pos _).symm.trans (by rw [h.q])
  have h₅ : (F (n/2):ℝ) = (x+e+a)*U := (N_mul h.pos _).symm.trans (by rw [h.p])
  change ((recent y \ recent n).card:ℝ) = _ ∧ _
  constructor
  · linarith only [h₁,h₂,h₃,h₄,h₅]
  have hy : 2 ≤ y := by
    have := h.big
    have hm : 3*s ≤ y := h.mid
    omega
  have hx : Real.sqrt y = x*U := by
    have hx : 0 ≤ x := by linarith only [h.feasible.xl]
    have hu := h.pos
    have he : (x*U)^2 = y := by rw [mul_pow,h.xy]
    rw [← he,Real.sqrt_sq (by positivity)]
  have ht := Strong.upper y hy
  rw [hx] at ht
  linarith only [h₂,h₅,ht,show 0 ≤ x*U from hx ▸ Real.sqrt_nonneg _]

/-- For each mark in the upper half at contact y, evaluate the same
charge at y and at the cut determined by L. -/
def invoice (U : ℝ) (y s : ℕ) (x c d k L : ℝ) (i : ℕ) :=
  charge c d k (N U (y-rosen i)) (past U (cut y s (x^2/2-L)) (rosen i))

theorem Frame.budget {j : ℕ} (h : Frame n (rosen j) s U x e a f)
    (hw : Works x e a f c d k L l p u) :
    (∑ i ∈ recent (rosen j), invoice U (rosen j) s x c d k L i) ≤
      (1+d-c)*rows U (rosen j) +
      U*(c*(x^2/2-L+2*(1/U)^2-f^2/2)+d*(1.188*k)^2/4+0.22224) := by
  have hh := h.window hw.hh (by linarith only [hw.ll])
  simp only [invoice,charge,sum_add_distrib,sum_sub_distrib,← mul_sum,rows]
  linarith only [mul_le_mul_of_nonneg_left hh hw.cp,
    mul_le_mul_of_nonneg_left (normalized_hinge h.pos j k hw.kp) hw.dp,extra_bound h.pos j]

theorem Frame.estimate {j : ℕ} (h : Frame n (rosen j) s U x e a f)
    (last' : LastAt n j) (hw : Works x e a f c d k L l p u) :
    rows U n / U ≤
      (1+d-c)*(rows U (rosen j)/U) +
      c*(x^2/2-L+2*(1/U)^2-f^2/2)+d*(1.188*k)^2/4+0.22224 +
      (0.847*x-e-a)*(1.188-d*k)-a*((1+d-l)*(x+e-f)+p) := by
  let y := rosen j
  let g := invoice U y s x c d k L
  have sub : recent n ⊆ recent y := recent_subset last'
  have large : rows U n ≤ ∑ i ∈ recent n, (g i+(1.188-d*k)) := by
    apply sum_le_sum
    intro i hi
    exact h.large_row (mem_recent.mp (sub hi)).2 (mem_recent.mp hi).1 hw
  have small : (∑ _i ∈ recent y \ recent n, ((1+d-l)*(x+e-f)+p)) ≤
      ∑ i ∈ recent y \ recent n, g i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hi
    have hm : rosen i ≤ y := (mem_recent.mp hl).2
    have hn : y ≤ n := last'.1
    have ha : 2*rosen i ≤ n := le_of_not_gt (fun hh => hu (mem_recent.mpr ⟨hh,hm.trans hn⟩))
    exact h.small_row hm ha hw
  have he : (∑ i ∈ recent y \ recent n, g i)+(∑ i ∈ recent n, g i) = ∑ i ∈ recent y, g i :=
    sum_sdiff sub
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at large
  rw [sum_const,nsmul_eq_mul] at small
  have hb := h.budget hw
  change (∑ i ∈ recent y, g i) ≤ _ at hb
  obtain ⟨hc,hd⟩ := h.cards last'
  rw [show ((recent y \ recent n).card:ℝ) = a*U from hc] at small
  rw [div_le_iff₀ h.pos]
  have ha := congrArg (fun r => (1+d-c)*r)
    (div_mul_cancel₀ (rows U (rosen j)) h.pos.ne')
  linarith only [large,small,he,hb,mul_le_mul_of_nonneg_right hd hw.gp,ha]

end
end Erdos954.Max.Band

namespace Erdos954.Max.Band

set_option maxHeartbeats 1500000

/-- The saving in the row estimate is 0.00006 after normalization.
Here U² = n - rosen j > 3n/103, so this also separates the original ratio. -/
theorem central_bound (n j : ℕ) (hn : 1012028 < n) (hc : Central n j) :
    200000 * solutionCount n < 233333 * n := by
  obtain ⟨hl,lo,hi⟩ := hc
  obtain ⟨U,x,e,a,f,h⟩ := makeFrame hn (Nat.add_sub_of_le hl.1).symm lo hi
  obtain ⟨c,d,k,L,l,p,u,w⟩ := initial_sound complete x e a f h.feasible
  have hp := h.pos
  have hs := h.estimate hl w
  rw [h.contact] at hs
  have ht := rows_eq hp n
  rw [h.p] at ht
  have hv : 0 ≤ 1/U := by positivity
  have hq : 0 ≤ x+e := h.q ▸ N_nn hp _
  have hr : (c-d)*(x+e)*(1/U)/2 ≤ u := by
    rcases le_total d c with hd|hd
    · linarith only [w.ub,mul_le_mul_of_nonneg_left h.fine
        (mul_nonneg (sub_nonneg.mpr hd) hq)]
    · linarith only [w.up,mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) hq) hv]
  have hw := w.total
  unfold loss at hw
  have hh : (solutionCount n:ℝ)/U^2 < 7/6*(x^2+1)-0.00006 := by
    linarith only [hs,ht,hr,hw,mul_le_mul_of_nonneg_left h.fine h.feasible.al,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h.small 2) (add_nonneg w.cp w.dp)]
  rw [div_lt_iff₀ (sq_pos_of_pos hp)] at hh
  have he : (n:ℝ) = (rosen j:ℝ)+(n-rosen j:ℕ) := by exact_mod_cast h.sum
  have hl' : 3*(rosen j:ℝ) < 100*((n-rosen j:ℕ):ℝ) := by exact_mod_cast lo
  have final : 200000*(solutionCount n:ℝ) < 233333*n := by
    linarith only [hh,he,h.us,h.xy,hl',Nat.cast_nonneg (α:=ℝ) (rosen j)]
  exact_mod_cast final

theorem separated (n : ℕ) (hp : 0 < n) (hne : n ≠ 6) :
    200000 * solutionCount n < 233333 * n :=
  separation_reduction (by decide : 1000000 ≤ 1012028) Pack.Base1600.maximum central_bound n hp hne

theorem certified : ExactMaximum := by
  intro n
  refine ⟨covers n, ?_⟩
  by_cases h0 : n = 0
  · subst n
    have h := pin 0
    rw [rosen_zero] at h
    omega
  by_cases h6 : n = 6
  · subst n
    rw [at_six]
    omega
  have := separated n (by omega) h6
  omega

end Erdos954.Max.Band
