import RectangleSides
/-!
# Checking rational bounds on real powers by natural numbers
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
variable {M A U B W C Z m : ℕ}

def ratio (M A : ℕ) := (A:ℝ) / M

def factor (n : ℕ) := ((n:ℝ)+1) / n

lemma ratio_valid (p : 0 < M) (e : A < M) : Valid (ratio M A) := by
  unfold ratio
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast e)⟩

lemma factor_bounds (h : 0 < n) : 1 < factor n ∧ factor n ≤ 2 := by
  have q : 1 ≤ (n:ℝ) := by exact_mod_cast h
  unfold factor
  rw [one_lt_div (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith

lemma root_id (e : 0 ≤ v) (h : a * n = (m:ℝ)) : (v^a)^n = v^m := by
  rw [← Real.rpow_natCast,← Real.rpow_mul e,h,Real.rpow_natCast]

lemma root_lower (p : 0 < M) (j : 0 < n) (h : a * n = ((n+m:ℕ):ℝ))
    (d : B^n*M^m ≤ A^(n+m)) : ratio M B ≤ (ratio M A)^a := by
  unfold ratio
  apply le_of_pow_le_pow_left₀ j.ne' (by positivity)
  rw [root_id (by positivity) h,div_pow,div_pow,pow_add (M:ℝ)]
  have r : (B:ℝ)^n * (M:ℝ)^m ≤ (A:ℝ)^(n+m) := by exact_mod_cast d
  field_simp
  exact r

lemma time_upper (p : 0 < M) (j : 0 < n) (d : W^(n+1) ≤ Z^n*M) :
    (ratio M W)^(factor n) ≤ ratio M Z := by
  unfold ratio
  apply le_of_pow_le_pow_left₀ j.ne' (by positivity)
  have k : factor n * n = ((n+1:ℕ):ℝ) := by
    unfold factor
    rw [div_mul_cancel₀ _ (by positivity)]
    push_cast
    rfl
  rw [root_id (by positivity) k,div_pow,div_pow,pow_succ (M:ℝ)]
  have r : (W:ℝ)^(n+1) ≤ (Z:ℝ)^n * M := by exact_mod_cast d
  field_simp
  rwa [mul_comm (M:ℝ)]

#print axioms ratio_valid
#print axioms factor_bounds
#print axioms root_id
#print axioms root_lower
#print axioms time_upper
end YMCS.Marked.FiniteLevel.Rectangle
