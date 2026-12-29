import CalibratedPanel

/-!
# A fixed positive additive log budget at the long time is sufficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}

variable {δ c : ℝ}

lemma form_budget (q : 0 < m) (i : 0 < δ) :
    FormBound H m (exp (m*c+C)) ↔ weights H c δ 0 ≤ exp (C/(δ*m)) := by
  rw [← form_cap q i]
  have r : (0:ℝ) < m := by positivity
  field_simp

def FixedCost (α₀ w₀ : ℕ → ℝ) (g : ℝ) (k : ℤ) (R C : ℝ) :=
  ∀ᶠ n in atTop,
    let L := length R n
    ∃ T : Tower α₀ w₀ g k L 1 1, ∃ᶠ i in atTop,
      let m := ticksAt α₀ L (ratio n) i
      FormBound (T.panel i) m (exp (m*charge α₀ w₀ L i+C))

theorem FixedCost.rank (p : 0 < g) (a : Candidate g k P) (b : Profile α₀ w₀ g k P)
    (j : ∀ i, 0 < α₀ i) (t : Tendsto α₀ atTop (𝓝[>] 0)) (u : 0 < R)
    (h : FixedCost α₀ w₀ g k R C) : StableRank P := by
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  refine (calibrated_iff p a u V).mp (Summable.of_norm_bounded_eventually (inv_ratio_sum C) ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n y
  obtain ⟨T,f⟩ := y
  have i := long u n
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg i.le (top_nonnegative a V i))]
  have w := ((tendsto_const_nhds (x:=C)).div (Strip.Cutoff.reading_limit j t i
    (ratio_pos n)) (ratio_pos n).ne').rexp
  apply exp_le_exp.mp
  exact le_of_tendsto_of_tendsto_of_frequently (unit_top b j t i V (unpriced p a i) T) w
    (f.mono fun m v => (form_budget (positive_ticks _ _ _ _) (div_pos (j m) i)).mp v)

lemma vanishing_cost (a : Candidate g k P) (p : 0 < g) (V : Spectrum (Stress.rect P))
    (q : 0 < d) (v : Uniform (Stress.rect P) z (log d)) (u : 0 < R) :
    Tendsto (fun n => ratio n * (length R n*log (V.L (length R n) (length R n) 0)))
      atTop (𝓝 0) := by
  have e := rank_price p a q v
  subst z
  obtain ⟨μ,i,w⟩ := v.fast q V.tr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (boosted u (half_pos i) (Real.sqrt_pos.mpr (mul_pos
      (by norm_num : (0:ℝ) < 108) (pref_pos d)))) ?_ ?_
  · exact Eventually.of_forall fun n =>
      mul_nonneg (ratio_pos n).le (mul_nonneg (long u n).le (top_nonnegative a V (long u n)))
  filter_upwards [(grows u).eventually (any_energy V q v i w)] with n r
  apply mul_le_mul_of_nonneg_left _ (ratio_pos n).le
  simpa only [zero_mul,sub_zero] using (le_abs_self _).trans (r 0 q).2

#print axioms form_budget
#print axioms FixedCost.rank
#print axioms vanishing_cost

end YMCS.Five.Exterior.Slab.AlongTime
