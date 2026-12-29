import RectangleGrid
/-!
# A rational certificate for one spatial extension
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

lemma plus_ratio (p : 0 < M) (A : ℕ) : 1+ratio M A = ((M:ℝ)+A)/M := by
  rw [add_div,div_self (by positivity)]
  rfl

lemma square_ratio (p : 0 < M) (l : U < M) :
    powerPair 2 (ratio M U) = ((M:ℝ)^2+(U:ℝ)^2)/((M:ℝ)+U)^2 := by
  rw [norm_pair (ratio_valid p l),Real.rpow_two,Real.rpow_two]
  unfold ratio
  field_simp

def cost (M n A U B : ℕ) : Bool :=
  decide (B^n*M^(n+2) ≤ A^(n+(n+2)) ∧
    (M^2+U^2)^n * (M+A)^(n+(n+2)) ≤ (M+U)^(2*n) * (M+B)^n * M^(n+2))

theorem cost_sound (p : 0 < M) (j : 0 < n) (e : A < M) (l : U < M) (d : cost M n A U B) :
    powerPair 2 (ratio M U) ≤ powerPair (2*factor n) (ratio M A) := by
  obtain ⟨i,k⟩ := of_decide_eq_true d
  have r : 2*factor n * n = ((n+(n+2):ℕ):ℝ) := by
    rw [mul_assoc,factor,div_mul_cancel₀ _ (by positivity)]
    push_cast
    ring
  have t := root_lower p j r i
  have g := (ratio_valid p e).1
  rw [norm_pair (ratio_valid p e),le_div_iff₀ (by positivity)]
  apply le_trans _ (add_le_add le_rfl t)
  have f : 0 ≤ ratio M B := by unfold ratio; positivity
  apply le_of_pow_le_pow_left₀ j.ne' (by positivity)
  rw [mul_pow,root_id (by positivity) r,square_ratio p l,plus_ratio p,plus_ratio p,
    div_pow,div_pow,div_pow,← pow_mul,pow_add (M:ℝ) n (n+2)]
  have q : ((M:ℝ)^2+(U:ℝ)^2)^n * ((M:ℝ)+A)^(n+(n+2)) ≤
      ((M:ℝ)+U)^(2*n) * ((M:ℝ)+B)^n * (M:ℝ)^(n+2) := by exact_mod_cast k
  field_simp
  linarith only [q]

#print axioms square_ratio
#print axioms cost_sound
end YMCS.Marked.FiniteLevel.Rectangle
