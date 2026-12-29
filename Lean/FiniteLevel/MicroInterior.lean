import MicroNormal
/-!
# Uniform complex convergence on every smaller concentric disk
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

lemma Disk.estimate (h : Disk f R) (e : ‖z‖ ≤ t) (a : t < 1) (m : ℕ) :
    ‖f ((R:ℂ)*z)‖ ≤ headCost f R m + 2*t^m*(1-t)⁻¹ := by
  have u := (norm_sub_norm_le _ _).trans (h.tail e a m)
  linarith only [u,prefix_le f R m (e.trans a.le)]

theorem Vanishing.uniform (v : Vanishing lmt F A) (a : 0 ≤ t) (b : t < 1) (p : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t → ‖F i ((A i:ℂ)*z)‖ < δ := by
  have h : Tendsto (fun m : ℕ => 2*t^m*(1-t)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul 2).mul_const (1-t)⁻¹
  obtain ⟨m,u⟩ := (h.eventually_lt_const (half_pos p)).exists
  filter_upwards [v.regular,(v.head m).eventually_lt_const (half_pos p)] with i r e z g
  linarith only [r.estimate g b m,e,u]

theorem Vanishing.interior (v : Vanishing lmt F A) (a : 0 ≤ t) (b : t < 1) (p : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ A i * t → ‖F i z‖ < δ := by
  filter_upwards [v.regular,v.uniform a b p] with i r u z g
  have w : ‖z/(A i:ℂ)‖ ≤ t := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.pos,div_le_iff₀ r.pos,mul_comm]
    exact g
  simpa only [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr r.pos.ne')] using u _ w

#print axioms Disk.estimate
#print axioms Vanishing.uniform
#print axioms Vanishing.interior

end Micro

end YMCS.Marked.FiniteLevel.Flow
