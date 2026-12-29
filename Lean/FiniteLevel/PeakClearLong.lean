import PeakClearCopies
/-!
# A path crossing a unit separation pays a factor of the mesh
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

variable {T : (Axis → Uniform M) → Uniform M}

lemma Separated.long_slide (p : Separated o h R F D E)
    (hh : 0 < h) (hc : 0 ≤ c) (e : ∀ j, ‖E j‖ ≤ c)
    (x : Site M) (hx : radius h o x ≤ R+3)
    (hop : Hops h (h*L) y) (hl : 1 ≤ L) (j : Axis) :
    ‖slide y (E j) x‖ ≤ L^2*(2*h*c) := by
  have a : 0 ≤ L := by linarith
  by_cases near : 2*(h*L) ≤ 1
  · have u := (abs_le.mp (hop.radial_change hh o x)).2
    rw [slide,p.inside _ _ (by linarith only [hx,u,near]),norm_zero]
    positivity
  have z : 1 ≤ 2*h*L^2 := by
    linarith only [near,mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith only [hl]) hh.le]
  exact ((norm_le_pi_norm _ _).trans (e j)).trans
    (by linarith only [mul_le_mul_of_nonneg_right z hc])

theorem Separated.long_row (p : Separated o h R F D E) (f : Row T h K)
    (hh : 0 < h) (hc : 0 ≤ c) (e : ∀ j, ‖E j‖ ≤ c)
    (x : Site M) (hx : radius h o x ≤ R+3) :
    ‖T E x‖ ≤ K*(2*h*c) := by
  obtain ⟨n,i,y,L,a,q₀,hop,cost,read⟩ := f
  rw [read,Finset.sum_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right cost (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p.long_slide hh hc e x hx (hop j) (q₀ j) _) (abs_nonneg _)

#print axioms Separated.long_slide
#print axioms Separated.long_row

end YMCS.Peak.Lattice
