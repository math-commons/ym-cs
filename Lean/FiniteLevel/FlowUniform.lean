import FlowShape
/-!
# A uniform curvature estimate on one relative scale
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}

open Mirror

lemma scaled_bound (u : suitable N j) (p : Prices 1 D) (h : PeriodBand j β) (k : ℤ) :
    |fluctuation N k β| * base j ^ 2 ≤
      108 * exp (fee k D) ^ 2 * (BulkFree.volume N)^2 := by
  have f := fund p k ((Real.log_le_log h.pos h.2).trans u.2.2)
  have v := fluctuation_bound u.1 p (u.2.1.trans h.1) f
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (base_pos _).le h.1 2)
    (abs_nonneg _)).trans ((le_div_iff₀ (pow_pos h.pos _)).mp v)

def bound (k : ℤ) (D : ℝ) := 648 * exp (fee k D) ^ 2

lemma bound_pos (k : ℤ) (D : ℝ) : 0 < bound k D := by unfold bound; positivity

theorem curve_bound (u : suitable (unitBox n m j 1) j) (v : suitable (unitBox n m j 2) j)
    (p : Prices 1 D) (h : x ∈ Set.Icc (1:ℝ) 2) (k : ℤ) :
    |curve k n m j x| ≤ bound k D * size n m j ^ 2 := by
  have g := scaled_bound u p (rel j h) k
  have y := scaled_bound v p (rel j h) k
  rw [show BulkFree.volume (unitBox n m j 2) = 2 * size n m j from
    copies (regularGrid m) n (j+1)] at y
  change _ ≤ 108 * exp (fee k D)^2 * size n m j ^ 2 at g
  rw [curve,abs_mul,abs_of_nonneg (sq_nonneg (base j))]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),bound]
  linarith only [g,y]

theorem grad_bound (u : suitable (unitBox n m j 1) j) (v : suitable (unitBox n m j 2) j)
    (p : Prices 1 D) (h : x ∈ Set.Icc (1:ℝ) 2) (t : y ∈ Set.Icc (1:ℝ) 2) (k : ℤ) :
    |grad k n m j y - grad k n m j x| ≤ bound k D * size n m j ^ 2 * |y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (𝕜:=ℝ) (1:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ z => (curve_at k n m j z).hasDerivWithinAt)
      (fun _ z => by rw [Real.norm_eq_abs]; exact curve_bound u v p z k) h t

#print axioms scaled_bound
#print axioms curve_bound
#print axioms grad_bound

end YMCS.Marked.FiniteLevel.Flow
