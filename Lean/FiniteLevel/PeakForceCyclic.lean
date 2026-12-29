import PeakForceResponse
/-!
# All orientations from the three independent one-link tests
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

lemma all_cyclic (f₀ : Axis → Axis → ℝ) (sym : ∀ i j, f₀ i j = f₀ j i)
    (zero : ∀ i, f₀ i i = 0) (ht : 0 ≤ t)
    (small : ∀ i, f₀ (i+1) (i+2) ≤ t) (i j : Axis) : f₀ i j ≤ t := by
  have d (k : Axis) : f₀ k k ≤ t := (zero k).le.trans ht
  have u : f₀ 1 2 ≤ t := small 0
  have v : f₀ 2 0 ≤ t := small 1
  have w : f₀ 0 1 ≤ t := small 2
  fin_cases i <;> fin_cases j
  · exact d 0
  · exact w
  · exact (sym 0 2).le.trans v
  · exact (sym 1 0).le.trans w
  · exact d 1
  · exact u
  · exact v
  · exact (sym 2 1).le.trans u
  · exact d 2

theorem Response.force (z : Response o h L J U F A₀)
    (cap : Cap U h) (link : LinkCap U h b)
    (hh : 0 < h) (sm : h ≤ 1/2) (stable : Holds o h L (b+2) 5 U A₀)
    (ht : 0 ≤ t) (low : (1+J)*h ≤ t) :
    Force U h F (radius h o) L t := by
  intro i j x hx
  refine all_cyclic (fun i j => ‖Shift.curl h (backwards (direct U)) F i j x‖)
    ?_ ?_ ht (fun k => (z.current_bound cap link hh sm stable x hx k).trans low) i j
  · intro a b
    simp only [Shift.curl,Pi.sub_apply]
    exact norm_sub_rev _ _
  intro a
  simp only [Shift.curl,sub_self,Pi.zero_apply,norm_zero]

#print axioms all_cyclic
#print axioms Response.force

end YMCS.Peak.Lattice
