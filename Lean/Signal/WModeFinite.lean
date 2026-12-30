import WModeControl
/-! A large localized contrast forces a coefficient from a finite list fixed before refinement. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

lemma perturb (K g : Plane.Base N → ℂ) {M : ℝ} (b : 0 < M)
    (h : ∀ x, ‖K x‖ ≤ M) (a : ∑ x, ‖g x‖ ≤ 1) {F P : Area → ℂ} {ε : ℝ}
    (w : ∀ x, ‖F x - P x‖ ≤ ε) :
    ‖against K g F - against K g P‖ ≤ (2*ε)*M := by
  have r : against K g F - against K g P =
      stencil (weights N (contrast F) - weights N (contrast P)) g (fun x y => K (x-y)) := by
    simp only [against,stencil,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [r]
  refine (stencil_bound _ (fun x y => h (x-y))).trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) a).trans ?_) b.le)
  simp only [Pi.sub_apply,weights,← sub_div]
  refine sample_card (N:=N) (f:=fun x => contrast F (chart N x)-contrast P (chart N x)) ?_
  intro x
  rw [contrast,contrast,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (w _) (w _))

theorem finite_list (F : C(Area,ℂ)) {M ε : ℝ} (b : 0 < M) (e : 0 < ε) :
    ∃ (S : Finset Index) (δ : ℝ), 0 < δ ∧ (∀ m ∈ S, Odd (m 0)) ∧
      ∀ (N : Shape) (K g : Plane.Base N → ℂ), (∀ x, ‖K x‖ ≤ M) → (∑ x, ‖g x‖) ≤ 1 →
        ε ≤ ‖against K g F‖ → ∃ m ∈ S, δ < ‖coefficient K (character N m)‖ := by
  obtain ⟨P,r,z⟩ := approximate F (show 0 < ε/(8*M) by positivity)
  obtain ⟨S,B,s,l,h⟩ := control r
  refine ⟨S,ε/(4*B),by positivity,l,?_⟩
  intro N K g q w p
  by_contra! j
  have a := h N K g w _ (by positivity) j
  have d := perturb K g b q w z
  have v : B*(ε/(4*B)) = ε/4 := by field_simp
  have y : 2*(ε/(8*M))*M = ε/4 := by field_simp;norm_num
  rw [v] at a
  rw [y] at d
  linarith only [p,a,d,e,norm_le_norm_sub_add (against K g F) (against K g P)]

#print axioms finite_list

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
