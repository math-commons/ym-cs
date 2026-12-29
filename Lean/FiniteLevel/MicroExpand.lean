import MicroAnnulus
/-!
# Convergence on arbitrary scaled disks from a small neighborhood and local bounds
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
open Mirror.Perturb
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}
variable {I : Type} {lmt : Filter I} {F : I → ℂ → ℂ} {A : I → ℝ}

theorem expand (h : ∀ i, Differentiable ℂ (F i))
    (e : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in lmt, ∀ w : ℂ, ‖w‖ ≤ 1/2 → ‖F i w‖ < δ)
    (a : 1 ≤ R) (b : ∀ᶠ i in lmt, ∀ w : ℂ, ‖w‖ ≤ 2*R → ‖F i w‖ ≤ C)
    (g : 0 < δ) : ∀ᶠ i in lmt, ∀ w : ℂ, ‖w‖ ≤ R → ‖F i w‖ < δ := by
  have y := zero_lt_one.trans_le a
  obtain ⟨m,u⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
    ).eventually (eventually_ge_atTop (C/(δ/2)))).exists
  let D := δ/2/R^m
  have p : 0 < D := div_pos (half_pos g) (pow_pos y _)
  have v : C ≤ D*(2*R)^m := by
    rw [div_le_iff₀ (half_pos g)] at u
    rw [mul_pow]
    exact u.trans_eq (by unfold D; field_simp)
  filter_upwards [e _ g,e _ (mul_pos p (pow_pos (by norm_num : (0:ℝ)<1/2) m)),b]
    with i t j r z q
  rcases le_total ‖z‖ (1/2) with l|l
  · exact t z l
  have k := ring_bound (h i) (by norm_num : (0:ℝ)<1/2) (mul_pos two_pos y) m
    (fun w g => (j w g.le).le) (fun w g => (r w g.le).trans v) l (by linarith)
  have x := k.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) q m) p.le)
  unfold D at x
  rw [div_mul_cancel₀ _ (pow_pos y m).ne'] at x
  exact x.trans_lt (half_lt_self g)

#print axioms expand

end Micro

end YMCS.Marked.FiniteLevel.Flow
