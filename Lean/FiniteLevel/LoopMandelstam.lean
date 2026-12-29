import LoopRelations
/-!
# The Mandelstam identity and cyclic changes of base point in a joint limit
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {W : ℕ → Shape} {β : ℕ → ℝ} {l : ℕ}
variable {C : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}


theorem Converges.cyclic (t : Converges β l C φ P) {i j : ℕ}
    (a : ∀ᶠ k in atTop, ∃ (p q : List Dir) (h : (C k i).word = p ++ q),
      (C k j).toContour = (C k i).shift h) :
    Joint.operator P j = Joint.operator P i := by
  apply t.identify
  filter_upwards [a] with k r U
  obtain ⟨p,q,h,e⟩ := r
  rw [e,Contour.cyclic]

theorem Converges.product (t : Converges β l C φ P) {a b c d : ℕ}
    (h : ∀ᶠ j in atTop, ∃ p : (C j a).point = (C j b).point,
       (C j c).toContour = (C j a).chain (C j b).toContour p ∧
       (C j d).toContour = (C j a).chain (C j b).reverse p) :
    (2:ℂ) • (Joint.operator P a * Joint.operator P b) =
      Joint.operator P c + Joint.operator P d := by
  let f := fun v => 2 * observe a v * observe b v - (observe c v + observe d v)
  have cf : Continuous f :=
    ((continuous_const.mul (observe_cont a)).mul (observe_cont b)).sub
      ((observe_cont c).add (observe_cont d))
  have q : ∀ᵐ v ∂(P : Measure TraceBox), f v = 0 := by
    refine t.relation cf ?_
    filter_upwards [h] with j r U
    obtain ⟨p,x,y⟩ := r
    unfold f
    simp only [observe_value,x,y,sub_eq_zero]
    exact (C j a).product _ p U
  apply ContinuousLinearMap.ext
  intro g
  apply Lp.ext
  let A := Joint.operator P
  rw [_root_.smul_apply,mul_apply_eq_comp,_root_.add_apply]
  filter_upwards [q,Joint.apply_ae P a (A b g),Joint.apply_ae P b g,Joint.apply_ae P c g,
    Joint.apply_ae P d g,Lp.coeFn_add (A c g) (A d g),Lp.coeFn_smul (2:ℂ) (A a (A b g))]
    with v y u i j k x w
  simp only [A] at u x w
  rw [w,x,Pi.add_apply,Pi.smul_apply,u,i,j,k,smul_eq_mul]
  unfold f at y
  linear_combination g v * y

#print axioms Converges.cyclic
#print axioms Converges.product

end YMCS.Torus.WilsonLoop
