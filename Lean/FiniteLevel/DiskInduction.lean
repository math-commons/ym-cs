import DiskLoss
/-!
# Propagation of a small value to finitely many Taylor coefficients
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

structure Family (f : ℝ → ℂ → ℂ) : Prop where
  reg : ∀ t, 1/2 ≤ t → t ≤ 1 → Regular (f t)
  cool : ∀ s t, 1/2 ≤ s → s ≤ t → t ≤ 1 →
    ∀ h : ℝ, 0 ≤ h → h < 1 → ‖f t h‖ ≤ ‖f s h‖ ^ (t/s)

variable {f : ℝ → ℂ → ℂ}
def TaylorAt (f : ℝ → ℂ → ℂ) (s : ℝ) (K : ℕ) (B : ℝ) (i : ℕ) :=
  ∀ t : ℝ, startAt K s i ≤ t → t ≤ 1 → Small (f t) (i+1) (exp (-priceAt K B i))

lemma Family.initial (v : Family f) (a : 1/2 ≤ s) (b : s ≤ 3/4)
    (q : ‖f s 0‖ ≤ exp (-priceAt K B 0)) : TaylorAt f s K B 0 := by
  intro t i j m hm
  have h : s ≤ t := by simpa [startAt] using i
  have z := v.reg s a (by linarith)
  have d := v.cool s t a h j 0 le_rfl zero_lt_one
  have e : ‖f s 0‖ ≤ 1 := z.cap 0 (by simp)
  simp only [Complex.ofReal_zero] at d
  have l : m = 0 := by omega
  rw [l,(v.reg t (a.trans h) j).origin]
  refine d.trans (le_trans ?_ q)
  rcases (norm_nonneg (f s 0)).eq_or_lt with z₀|z₀
  · rw [← z₀,zero_rpow (div_ne_zero (by linarith) (by linarith))]
  exact (rpow_le_rpow_of_exponent_ge z₀ e
    ((one_le_div (by linarith : 0 < s)).mpr h)).trans_eq (Real.rpow_one _)

lemma Family.step (v : Family f) (a : 1/2 ≤ s) (b : s ≤ 3/4)
    (w : (K+3:ℝ)^2+(K+3:ℝ) ≤ B) (o : i < K)
    (c : TaylorAt f s K B i) : TaylorAt f s K B (i+1) := by
  intro t it jt m hm
  have k : 0 < K := by omega
  have u := start_lower a i K
  have l := start_upper o.le k b
  obtain ⟨q,e,r⟩ := start_step a o it jt
  have p := (v.reg _ u l)
  have p' := v.reg t (u.trans q) jt
  have g := c t q jt
  have M : 1 ≤ B := by nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  rcases lt_or_eq_of_le (show m ≤ i+1 by omega) with d|d
  · exact (g _ d).trans (price_falls k (by linarith) o)
  subst m
  let D := priceAt K B (i+1)
  have big : B ≤ D := price_floor k (by linarith) _
  let h := exp (-(16*K*D)/(↑(i+1:ℕ)+1:ℝ))
  have h₀ : 0 < h := exp_pos _
  have pair := sample_drop o (M.trans big) e
  have upper : h ≤ 1/2 := by
    apply pair.1.trans
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (2*D)])
  have eq : h^(i+1+1) = exp (-priceAt K B i) := by
    rw [price_step o]
    exact sample_power (i+1) _
  exact (sample_next p p' h₀ upper (eq.symm ▸ c _ le_rfl l : Small _ (i+1) _)
    (eq.symm ▸ g) (by linarith [show (0:ℝ) < 1/(4*K) by positivity]) r
    (v.cool _ _ u q jt h h₀.le (by linarith))).trans
    (drop_bill o (w.trans big) pair.1 pair.2)

#print axioms Family.initial
#print axioms Family.step

end YMCS.Marked.FiniteLevel.ThinDisk
