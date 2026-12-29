import RectangleScale
/-!
# Checking spatial extensions at comparison order eleven sixths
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

def order : ℝ := 11/6
lemma ord : 1 < order := by norm_num [order]

lemma upper {L : ℕ} (p : 0 < M) (i : U^11 ≤ L^6*M^5) :
    (ratio M U)^order ≤ ratio M L := by
  unfold ratio
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
  have k : order * ((6:ℕ):ℝ) = ((6+5:ℕ):ℝ) := by norm_num [order]
  rw [root_id (by positivity) k,div_pow,div_pow,pow_add (M:ℝ)]
  have r : (U:ℝ)^(6+5) ≤ (L:ℝ)^6 * (M:ℝ)^5 := by exact_mod_cast i
  field_simp
  linarith only [r]

lemma power_exps (j : 0 < n) :
    order * ((6*n:ℕ):ℝ) = ((11*n:ℕ):ℝ) ∧
    order * factor n * ((6*n:ℕ):ℝ) = ((11*n+11:ℕ):ℝ) := by
  unfold order factor
  push_cast
  constructor
  · ring
  field_simp

def edge (M n A U B L : ℕ) : Bool :=
  decide (B^(6*n)*M^(5*n+11) ≤ A^(11*n+11) ∧ U^11 ≤ L^6*M^5 ∧
    (M+L)^(6*n) * (M+A)^(11*n+11) ≤ (M+B)^(6*n) * (M+U)^(11*n) * M^11)

theorem edge_sound {L : ℕ} (p : 0 < M) (j : 0 < n) (e : A < M) (l : U < M)
    (d : edge M n A U B L) :
    powerPair order (ratio M U) ≤ powerPair (order*factor n) (ratio M A) := by
  obtain ⟨i,k,r⟩ := of_decide_eq_true d
  obtain ⟨a,b⟩ := power_exps j
  have m : 0 < 6*n := by positivity
  have y := b
  rw [show 11*n+11 = 6*n+(5*n+11) by omega] at y i
  have t := root_lower p m y i
  have h := upper p k
  have g := (ratio_valid p e).1
  have o := (ratio_valid p l).1
  rw [norm_pair (ratio_valid p e),norm_pair (ratio_valid p l),
      div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl h) (by positivity :
    0 ≤ (1 + ratio M A) ^ (order * factor n))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl t) (by positivity))
  have f : 0 ≤ ratio M B := by unfold ratio; positivity
  apply le_of_pow_le_pow_left₀ m.ne' (by positivity)
  rw [mul_pow,mul_pow,root_id (by positivity) a,root_id (by positivity) b,
    plus_ratio p,plus_ratio p,plus_ratio p,plus_ratio p,
    div_pow,div_pow,div_pow,div_pow,pow_add (M:ℝ) (11*n) 11]
  have q : ((M:ℝ)+L)^(6*n) * ((M:ℝ)+A)^(11*n+11) ≤
      ((M:ℝ)+B)^(6*n) * ((M:ℝ)+U)^(11*n) * (M:ℝ)^11 := by exact_mod_cast r
  field_simp
  linarith only [q]

#print axioms ord
#print axioms upper
#print axioms power_exps
#print axioms edge_sound
end YMCS.Marked.FiniteLevel.Rectangle
