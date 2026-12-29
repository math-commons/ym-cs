import NinetyCut

/-!
# Strict growth of the vanishing order under cooling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

/-- A germ with a finite order of vanishing. -/
def Order (f : ℝ → ℝ) (b : ℝ) (n : ℕ) :=
  ∃ g, AnalyticAt ℝ g b ∧ g b ≠ 0 ∧ ∀ᶠ z in 𝓝 b, f z = (z-b)^n * g z

lemma analytic_order (a : AnalyticAt ℝ f b) (d : ¬∀ᶠ z in 𝓝 b, f z = 0) :
    ∃ n, Order f b n := by
  simpa only [Order,smul_eq_mul] using a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr d

theorem order_lt (a : Order f b n) (d : Order g b j) (z : g b = 0)
    (p : 1 < t) (e : ∀ᶠ x in 𝓝 b, 0 ≤ f x ∧ f x ≤ g x ^ t ∧ 0 ≤ g x) :
    j < n := by
  by_contra! u
  obtain ⟨v,hv,nv,ov⟩ := a
  obtain ⟨w,hw,_,ow⟩ := d
  have k : 0 < t-1 := sub_pos.mpr p
  have cg : ContinuousAt g b := by
    refine (show ContinuousAt (fun x => (x-b)^j * w x) b from
      ((continuousAt_id.sub continuousAt_const).pow _).mul hw.continuousAt).congr ?_
    exact ow.mono fun _ h => h.symm
  have l := ((hw.continuousAt.tendsto.abs).mul
    (cg.tendsto.rpow_const (.inr k.le))).mono_left (nhdsWithin_le_nhds (s:={b}ᶜ))
  rw [z,zero_rpow k.ne',mul_zero] at l
  have m : |v b| ≤ 0 := by
    apply le_of_tendsto_of_tendsto (hv.continuousAt.tendsto.abs.mono_left nhdsWithin_le_nhds) l
    have small : ∀ᶠ x in 𝓝 b, |x-b| < 1 :=
      Eventually.mono (Metric.ball_mem_nhds b one_pos) fun x hx => by
        rwa [Real.dist_eq] at hx
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds e,nhdsWithin_le_nhds ov,
      nhdsWithin_le_nhds ow,nhdsWithin_le_nhds small] with x q ex vx wx sx
    have h : x-b ≠ 0 := sub_ne_zero.mpr q
    apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr h) n)
    rw [← abs_pow,← abs_mul,← vx,abs_of_nonneg ex.1,abs_pow]
    apply ex.2.1.trans
    have eq : g x ^ t = g x * g x ^ (t-1) := by
      calc
        _ = g x ^ (1 + (t-1)) := by ring_nf
        _ = _ := by rw [rpow_add_of_nonneg ex.2.2 zero_le_one k.le,rpow_one]
    rw [eq,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg ex.2.2 _)
    rw [← abs_of_nonneg ex.2.2,wx,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (abs_nonneg _) sx.le u) (abs_nonneg _)
  exact (abs_pos.mpr nv).not_ge m

/-- A common zero persists at every width for any analytic family satisfying
the exterior power inequality on an open interval of times. -/
theorem spread {A : ℝ → ℝ → ℝ} {D : Set ℝ} (o : IsOpen D) (v : IsPreconnected D)
    (m : b ∈ D) (q : 0 ≤ L)
    (a : ∀ t, L < t → AnalyticOnNhd ℝ (A t) D)
    (h : ∀ t, L < t → ∀ x ∈ D, 0 ≤ A t x)
    (z : ∀ t, L < t → A t b = 0)
    (d : ∀ s t, L < s → s < t → ∀ x ∈ D, A t x ≤ A s x ^ (t/s))
    (p : L < t) (i : x ∈ D) : A t x = 0 := by
  have none (n : ℕ) : ∀ τ, L < τ → ¬Order (A τ) b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro τ r w
      obtain ⟨σ,k,l⟩ := exists_between r
      have j := one_lt_div (q.trans_lt k) |>.mpr l
      have u : ¬∀ᶠ y in 𝓝 b, A σ y = 0 := by
        intro f
        apply (a τ r b m).exists_eventuallyEq_pow_smul_nonzero_iff.mp
          (by simpa only [Order,smul_eq_mul] using (show ∃ n, Order (A τ) b n from ⟨n,w⟩))
        filter_upwards [f,o.mem_nhds m] with y hy g
        have e := d σ τ k l y g
        rw [hy,zero_rpow (zero_lt_one.trans j).ne'] at e
        exact le_antisymm e (h τ r y g)
      obtain ⟨j₀,b₀⟩ := analytic_order (a σ k b m) u
      exact ih j₀ (order_lt w b₀ (z σ k) j ((o.eventually_mem m).mono
        fun y g => ⟨h τ r y g,d σ τ k l y g,h σ k y g⟩)) σ k b₀
  have h₀ : ∀ᶠ y in 𝓝 b, A t y = 0 := by
    by_contra e
    obtain ⟨n,k⟩ := analytic_order (a t p b m) e
    exact none n t p k
  exact (a t p).eqOn_of_preconnected_of_frequently_eq
    (g:=fun _ => 0) (fun _ _ => analyticAt_const) v m
    ((h₀.filter_mono nhdsWithin_le_nhds).frequently) i

#print axioms analytic_order
#print axioms order_lt
#print axioms spread

end YMCS.Five.Exterior.OneSquare
