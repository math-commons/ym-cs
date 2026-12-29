import PeakBallNearby
/-!
# Long translations are paid for by one second moment
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}

def crossingCost (h r b : ℝ) := 2*h/r*b + 32000*r*√r*(h/r)^2

lemma crossing_pos (hh : 0 < h) (hr : 0 < r) (hb : 0 ≤ b) : 0 ≤ crossingCost h r b := by
  unfold crossingCost
  positivity

lemma far_bound (hh : 0 < h) (hr : h ≤ r) (a : r ≤ R) (d : R ≤ 61*r)
    (f : ∀ x, ‖w x‖ ≤ 2) (o y : Site M) :
    whole h (crossing h o R y w) ≤ 32000*r*√r := by
  refine (whole_sub _ _ _).trans ?_
  rw [whole_slide hh]
  have v := masked hh hr a d (by norm_num : (0:ℝ) ≤ 2) (o:=o) (w:=w) (fun x _ => f x)
  have u := masked hh hr a d (by norm_num : (0:ℝ) ≤ 2) (o:=o) (w:=slide y w)
    (fun x _ => f (x+y))
  exact (add_le_add v u).trans_eq (by ring)

theorem Hops.crossing_le (e : Hops h (h*L) y) (hh : 0 < h) (hr : h ≤ r)
    (a : r ≤ R) (d : R ≤ 61*r) (len : 1 ≤ L) (f : ∀ x, ‖w x‖ ≤ 2)
    (local₀ : localNorm h o (2*R+2*r) w ≤ b) :
    whole h (crossing h o R y w) ≤ L^2 * crossingCost h r b := by
  have rp := hh.trans_le hr
  have lp := zero_lt_one.trans_le len
  have bp := (local_nonneg hh _ _ _).trans local₀
  unfold crossingCost
  rw [mul_add]
  by_cases low : h*L ≤ r
  · refine (e.nearby hh (by positivity) hr a low o w).trans
      (le_add_of_le_of_nonneg ?_ (by positivity))
    refine (mul_le_mul_of_nonneg_left local₀ (by positivity : 0 ≤ 2*(h*L)/r)).trans ?_
    rw [show 2*(h*L)/r*b = L*(2*h/r*b) by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [len]) (by positivity)
  refine (far_bound hh hr a d f o y).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  have s₀ : 1 ≤ L*(h/r) := by
    rw [← mul_div_assoc,le_div_iff₀ rp]
    linarith
  have t₀ := pow_le_pow_left₀ zero_le_one s₀ 2
  refine le_trans ?_ (le_of_eq (show 32000*r*√r*(L*(h/r))^2 = _ by ring))
  exact le_mul_of_one_le_right (by positivity) (by simpa using t₀)

#print axioms far_bound
#print axioms Hops.crossing_le

end YMCS.Peak.Lattice
