import StairForms

/-!
# A linear choice of time aspect for the weighted two-square test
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

lemma cap_room (q : 0 < r) : log r + 1/(8*(r:ℝ)+1) ≤ cap r := by
  have p : (0:ℝ) < r := by exact_mod_cast q
  have e := log_le_sub_one_of_pos (div_pos p (show 0 < (r:ℝ)+1/8 by positivity))
  rw [log_div p.ne' (by positivity)] at e
  have z : (r:ℝ)/(r+1/8)-1 = - (1/(8*(r:ℝ)+1)) := by
    field_simp
    ring
  rw [z] at e
  unfold cap
  linarith only [e]

def aspect (r : ℕ) (K : ℝ) := 2*(8*(r:ℝ)+1)*r*K

lemma aspect_enough (q : 0 < r) (b : 6 ≤ K) (v : aspect r K ≤ H) :
    K ≤ H ∧ multiplierAt K H * log r < cap r := by
  have i : (1:ℝ) ≤ r := by exact_mod_cast q
  have j : (0:ℝ) < r := one_pos.trans_le i
  have k : 0 < K := by linarith
  have y : 2*(8*(r:ℝ)+1)*r*K ≤ H := v
  have h : 0 < H := lt_of_lt_of_le (by positivity) y
  constructor
  · exact (le_mul_of_one_le_left k.le (one_le_mul_of_one_le_of_one_le
      (by linarith : 1 ≤ 2*(8*(r:ℝ)+1)) i)).trans y
  refine lt_of_lt_of_le ?_ (cap_room q)
  rw [multiplierAt,coefficient,show 8*(9/4*K)/9 = 2*K by ring,add_mul,one_mul]
  apply add_lt_add_right
  rw [div_mul_eq_mul_div,div_lt_div_iff₀ h (by positivity)]
  have d : (2*K-1)*log r < 2*K*r := by
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos j)
      (show 0 ≤ 2*K-1 by linarith),b,i]
  linarith only [mul_lt_mul_of_pos_right d (show 0 < 8*(r:ℝ)+1 by positivity),y]

#print axioms cap_room
#print axioms aspect_enough

end YMCS.Five.Exterior.Slab.AlongTime.Window
