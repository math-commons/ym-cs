import StairHeat

/-!
# An unsuccessful step must move a fixed fraction of the distance to an integer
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

lemma exp_step (u : 0 ≤ y) (v : y ≤ x) : x-y ≤ exp x - exp y := by
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,add_sub_cancel] at a
  linarith only [a,mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr u) (sub_nonneg.mpr v)]

lemma exp_cost (u : 0 ≤ y) (v : x ≤ cap r) :
    exp x - exp (x-y) ≤ ((r:ℝ)+1)*y := by
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (exp_pos x).le
  rw [← exp_add,← sub_eq_add_neg] at a
  have h := exp_le_exp.mpr v
  rw [cap,exp_log (by positivity)] at h
  linarith only [a,mul_le_mul_of_nonneg_right h u,u]

def Drop (τ x y : ℝ) :=
  τ/2 ≤ x-y ∧ ∃ d : ℕ, |(d:ℝ)-x| ≤ 3/2*(x-y)

lemma drop_of_round (u : 0 ≤ y) (v : x ≤ cap r) (p : 0 < τ) (b : τ/2 < x-y)
    (c : 0 ≤ e) (q : 2048*((r:ℝ)+1)*e ≤ τ)
    (a : |(d:ℝ)-exp (x-e)| ≤ 4/3 * (exp (x-e)-exp (y-111*e))) :
    Drop τ (exp x) (exp y) := by
  have z : y ≤ x := by linarith
  have m := b.le.trans (exp_step u z)
  have t := exp_cost c v
  have g := exp_cost (by positivity : 0 ≤ 111*e) (z.trans v)
  have i := exp_le_exp.mpr (sub_le_self x c)
  obtain ⟨j,k⟩ := abs_le.mp a
  refine ⟨m,d,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [j,m,t,g,q,i,p]
  linarith only [k,m,g,q,i,p]

theorem drop_cube (h : Trace F) (v : 6 ≤ K) (p : 0 < τ)
    (u : start F K ≤ cap r) (a : 2048*((r:ℝ)+1)*cost F K ≤ τ)
    (b : τ/2 < start F K - diff F K 3 3 3) :
    Drop τ (exp (start F K)) (exp (diff F K 3 3 3)) := by
  have j : 3 ≤ K := by linarith
  have i := positive h (by norm_num) (by norm_num) (by norm_num) j j j
  obtain ⟨d,w⟩ := round_cubes h v
  exact drop_of_round i u p b (cost_nn h (by linarith)) a w

#print axioms exp_step
#print axioms exp_cost
#print axioms drop_of_round
#print axioms drop_cube

end YMCS.Five.Exterior.Slab.AlongTime.Window
