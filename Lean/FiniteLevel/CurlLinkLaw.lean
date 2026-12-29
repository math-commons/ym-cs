import CurlContraction
/-!
# Every direction and color has exactly the scalar inverse-Laplacian covariance
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

variable {y : Point L} {r : Grid L}

lemma link_complex (x y : Point L) (a b : Axis) (c d : Color) :
    inner ℂ (linkVector L d y b) (linkVector L c x a) =
      if c = d ∧ a = b then propagator (x-y) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]
  by_cases h : c = d
  · subst d
    simp [linkVector,ite_mul,apply_ite,Finset.sum_ite_eq,base_sum]
    split <;> tauto
  rw [if_neg (by simp [h])]
  refine sum_eq_zero fun e _ => sum_eq_zero fun r _ => ?_
  by_cases p : c = e
  · have q : d ≠ e := fun s => h (p.trans s.symm)
    simp [linkVector,q]
  simp [linkVector,p]

lemma link_inner (x y : Point L) (a b : Axis) (c d : Color) :
    ⟪linkVector L c x a,linkVector L d y b⟫ =
      if c = d ∧ a = b then scalar (x-y) else 0 := by
  have g (u v : Noise L) : ⟪u,v⟫ = (inner ℂ u v).re := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
    exact sum_congr rfl fun q _ => real_inner_eq_re_inner ℂ (u q) (v q)
  rw [real_inner_comm,g,link_complex]
  split <;> rfl

theorem link_covariance (x y : Point L) (a b : Axis) (c d : Color) :
    ∫ A, A c x a * A d y b ∂law L = if c = d ∧ a = b then scalar (x-y) else 0 := by
  rw [integrate (f:=fun A : Config L => A c x a * A d y b) (by fun_prop)]
  simp only [link,real_inner_comm (linkVector L c x a),real_inner_comm (linkVector L d y b)]
  rw [gaussian_inner,link_inner]

#print axioms link_complex
#print axioms link_inner
#print axioms link_covariance

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
