import StairRound

/-!
# Normalized powers constrain the change between two successive cubes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

variable {M i j₀ : ℕ} {e h D α₀ β ρ : ℝ}

lemma scaled_sum (h : HeatList f X) (z : ℝ) (q : 0 < m) :
    HasSum (fun i => (X i*exp (-z))^m) (exp (f m - m*z)) := by
  have t := (h.2.2 m (by exact_mod_cast q)).mul_right (exp (-z)^m)
  simp only [rpow_natCast] at t
  rw [show f m - m*z = f m + m*(-z) by ring,exp_add,exp_nat_mul]
  simpa only [mul_pow] using t

lemma rounded_line (h : HeatList f X) (p : 0 < K) :
    ∃ d : ℕ, |(d:ℝ)-exp (f 1-f K/K)| ≤
      4/3 * (exp (f 1-f K/K)-exp (f 3-3*(f K/K))) := by
  have w : X 0 * exp (-(f K/K)) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),← log_le_iff_le_exp h.top,
      le_div_iff₀ p,mul_comm]
    exact log_mass_nn h p
  have v := scaled_sum h (f K/K) (show 0 < 1 by decide)
  have t := scaled_sum h (f K/K) (show 0 < 3 by decide)
  norm_num only [pow_one,Nat.cast_one,one_mul] at v
  norm_num only [Nat.cast_ofNat] at t
  exact heat_round (fun _ _ u => mul_le_mul_of_nonneg_right (h.2.1 u) (exp_pos _).le)
    (fun i => mul_nonneg (h.1 i) (exp_pos _).le) w v t

lemma slide_line (F : Box) (p : 0 < K) (t : ℝ) :
    F t 1 1 - t*(F K 1 1/K) = diff F K t 1 1 - t*cost F K := by
  simp only [diff,cost,LimitRank.excess,mul_one]
  field_simp
  ring

theorem round_cubes (h : Trace F) (p : 6 ≤ K) :
    ∃ d : ℕ, |(d:ℝ)-exp (start F K - cost F K)| ≤
      4/3 * (exp (start F K - cost F K) - exp (diff F K 3 3 3 - 111*cost F K)) := by
  have t : 0 < K := by linarith
  obtain ⟨X,w⟩ := h.lists one_pos one_pos
  obtain ⟨d,v⟩ := rounded_line w t
  have e := slide_line F t 1
  rw [one_mul,one_mul] at e
  rw [e,slide_line F t 3] at v
  have a := near h p (show (1:ℝ) ≤ 3 by norm_num) le_rfl le_rfl le_rfl
    (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1:ℝ) ≤ 3) le_rfl le_rfl le_rfl
  exact ⟨d,v.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (exp_le_exp.mpr (by linarith only [a]))) (by norm_num))⟩

#print axioms scaled_sum
#print axioms rounded_line
#print axioms slide_line
#print axioms round_cubes

end YMCS.Five.Exterior.Slab.AlongTime.Window
