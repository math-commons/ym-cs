import PeakFlatSplit
/-!
# A centered second difference controls one doubling of the tent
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

def jump (y : Site M) (w : Uniform M) : Uniform M := fun x => w (x+y) - w x
def bounce (y : Site M) (w : Uniform M) : Uniform M :=
  fun x => w (x+y) - w x - (w x - w (x-y))

lemma bounce_eq (y : Site M) (w : Uniform M) :
    bounce y w = - jump (-y) (jump y w) := by
  ext x
  simp only [bounce,jump,Pi.neg_apply,neg_sub,← sub_eq_add_neg,sub_add_cancel]

theorem tent_double (n : ℕ) (w : Uniform M) (x : Site M) :
    tentMean (2*n) w x = bary (fun a : Coords 2 => bary (fun b : Coords 2 =>
      tentMean n w (x + (tile M n b - tile M n a)))) := by
  unfold tentMean
  simp only [bary_prod (joinCube n),join_place]
  congr 1
  funext a
  rw [bary_comm]
  congr 1
  funext b
  congr 1
  funext c
  congr 1
  funext d
  congr 1
  abel

lemma tent_bounce (n : ℕ) (w : Uniform M) (x y : Site M) :
    tentMean n (bounce y w) x = tentMean n w (x+y) - tentMean n w x -
      (tentMean n w x - tentMean n w (x-y)) := by
  have a (z u : Site M) : (x+z-u)+y = x+y+z-u := by abel
  have d (z u : Site M) : (x+z-u)-y = x-y+z-u := by abel
  simp only [tentMean,bounce,a,d,bary_sub]

theorem one_scale (n : ℕ) (w : Uniform M) (x : Site M)
    (e : ∀ a d : Coords 2, ‖tentMean n (bounce (tile M n d - tile M n a) w) x‖ ≤ 2*b) :
    ‖tentMean (2*n) w x - tentMean n w x‖ ≤ b := by
  rw [tent_double]
  apply bary_even
  intro a d
  have z := e a d
  rw [tent_bounce,sub_eq_add_neg x,neg_sub] at z
  exact z

#print axioms tent_double
#print axioms one_scale

end YMCS.Peak.Lattice
