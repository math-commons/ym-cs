import UncutChain
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}

/-- The one-step budget depends on the product cB. This pointwise
version allows thresholds which vary with the terminal coupling. -/
theorem loss_paid (hl : 32 ≤ (l.val:ℝ)) (ht : 0 < τ) (hc : 0 < c)
    (hu : 32*c ≤ ρ/(2*τ)) (hd : 0 < D)
    (h : ∀ s : ℝ, 1 ≤ s → normal (s/2)/normal s ≤ D)
    (hb : τ ≤ B) (e : log (4*(l.val:ℝ)^3+3*D) ≤ 8*c*B) :
    ∀ M : Shape,
    exp (-lost (fine l M) c (l.val*B)) +
      (3*count (fine l M)*exp (-(c*(l.val*B))) + noiseCost M (B/τ) ρ)
      ≤ exp (-lost M c B) := by
  let K := 4*(l.val:ℝ)^3+3*D
  have hk : 0 < K := by unfold K; positivity
  intro M
  have b := ht.trans_le hb
  have i := count_pos M
  have a : exp (-(c*(l.val*B))) ≤ exp (-(32*c*B)) := by
    rw [exp_le_exp,neg_le_neg_iff]
    calc
      _ = c*(32*B) := by ring
      _ ≤ _ := by gcongr
  have j : exp (-(24*c*(l.val*B))) ≤ exp (-(32*c*B)) := by
    refine le_trans ?_ a
    rw [exp_le_exp,neg_le_neg_iff]
    gcongr
    linarith
  have m : exp (-(B/τ/2*ρ)) ≤ exp (-(32*c*B)) := by
    rw [exp_le_exp,neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_right hu b.le).trans_eq ?_
    ring
  have n : noiseCost M (B/τ) ρ ≤ 3*count M*D*exp (-(32*c*B)) := by
    have s := h _ ((one_le_div ht).mpr hb)
    unfold noiseCost
    exact mul_le_mul (mul_le_mul_of_nonneg_left s (by positivity)) m
      (exp_pos _).le (by positivity)
  have f : log K ≤ 8*c*B := e
  have p : K*exp (-(32*c*B)) ≤ exp (-(24*c*B)) := by
    rw [← exp_log hk,← exp_add,exp_le_exp]
    linarith only [f]
  rw [exp_lost,exp_lost,count_dilation]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p i.le)
  have x := mul_le_mul_of_nonneg_left j (show 0 ≤ (l.val:ℝ)^3*count M by positivity)
  have y := mul_le_mul_of_nonneg_left a (show 0 ≤ 3*((l.val:ℝ)^3*count M) by positivity)
  unfold K
  linarith only [x,y,n]

/-- One threshold for all inverse couplings on an upper ray.
No restriction on the aspect ratio or site count. -/
theorem loss_step (hl : 32 ≤ (l.val:ℝ)) (ht : 0 < τ) (hc : 0 < c)
    (hu : 32*c ≤ ρ/(2*τ)) :
    ∀ᶠ B : ℝ in atTop, ∀ M : Shape,
    exp (-lost (fine l M) c (l.val*B)) +
      (3*count (fine l M)*exp (-(c*(l.val*B))) + noiseCost M (B/τ) ρ)
      ≤ exp (-lost M c B) := by
  obtain ⟨D,hd,h⟩ := uniform_noise
  let K := 4*(l.val:ℝ)^3+3*D
  filter_upwards [eventually_ge_atTop τ,eventually_ge_atTop (log K/(8*c))]
    with B hb e
  apply loss_paid hl ht hc hu hd h hb
  rw [mul_comm _ B]
  exact (div_le_iff₀ (by positivity : 0 < 8*c)).mp e

theorem save_next (v : ForwardHistory l τ r ρ k n (l.val*B) W I J)
    (g : Saved W J (lost (fine l M) c (l.val*B))) (hr : 0 ≤ r)
    (a : Faces W I r (c*(l.val*B))) (Q : Cut l M) (p : 0 ≤ s) (eq : s = B/τ)
    (pass : Forward Q r ρ)
    (h : exp (-lost (fine l M) c (l.val*B)) +
      (3*count (fine l M)*exp (-(c*(l.val*B))) + noiseCost M (B/τ) ρ)
      ≤ exp (-lost M c B)) :
    Saved W (J.out Q p) (lost M c B) := by
  let x := exp (-lost M c B) - exp (-lost (fine l M) c (l.val*B))
  have a₀ := div_pos (normal_pos (B/τ/2)) (normal_pos (B/τ))
  have u := count_pos M
  have v₀ := count_pos (fine l M)
  have hx : 0 < x := by
    unfold x
    apply lt_sub_iff_add_lt'.mpr
    refine lt_of_lt_of_le (add_lt_add_right ?_ _) h
    unfold noiseCost
    positivity
  obtain ⟨good,pos,_⟩ := v.original
  refine pass.advance (R := -log x) p hr v.process good pos a g ?_ ?_
  · rw [neg_neg,exp_log hx,eq]
    exact le_sub_iff_add_le'.mpr h
  · rw [neg_neg,exp_log hx]
    unfold x
    linarith

end
end YMCS.Torus.Vacuum.Forest
