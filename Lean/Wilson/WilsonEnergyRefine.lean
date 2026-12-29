import WilsonEnergyBin
/-!
# Convergence of the bounded frequency approximation on each real energy
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}

variable {E : ∀ n, Atoms n} {α β : FiniteMeasure Band}

variable {ρ σ : FiniteMeasure ℝ}

variable {y : ℝ}


lemma rank_eventually (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, (rank n y).val = ⌊y*n⌋₊ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with n u
  have q : y*n ≤ ((n^2:ℕ):ℝ) := by
    push_cast
    rw [sq]
    exact mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)
  exact min_eq_left (Nat.floor_le_of_le q)

lemma rank_tendsto (p : 0 ≤ y) :
    Tendsto (fun n : ℕ => ((rank n y).val:ℝ)/n) atTop (𝓝 y) := by
  have c := (tendsto_const_nhds (x:=y)).sub
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [sub_zero] at c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' c tendsto_const_nhds ?_
    (Eventually.of_forall (fun n => (rank_range n p).2))
  filter_upwards [eventually_gt_atTop 0,rank_eventually y] with n h w
  have z : 0 < (n:ℝ) := by positivity
  simp only [Function.comp_apply,w]
  rw [le_div_iff₀ z,sub_mul,inv_mul_cancel₀ z.ne']
  linarith only [Nat.lt_floor_add_one (y*n)]

theorem label_limit (x : ℝ) : Tendsto (fun n => label (bin n x)) atTop (𝓝 x) := by
  by_cases e : x < 0
  · have h := (rank_tendsto (abs_nonneg x)).neg
    rw [abs_of_neg e,neg_neg] at h
    simpa only [label,bin,if_pos e,ite_true,abs_of_neg e] using h
  simpa only [label,bin,if_neg e,Bool.false_eq_true,ite_false,abs_of_nonneg (not_lt.mp e)] using
    rank_tendsto (not_lt.mp e)

#print axioms rank_eventually
#print axioms rank_tendsto
#print axioms label_limit
end YMCS.Torus.WilsonLoop.Profile.Quadrature
