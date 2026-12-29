import PhysicalMean
/-!
# Centered signed moments as exact Taylor coefficients on the regulator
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
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

def generating (k : ℤ) (β : ℝ) (f : Torus.Field N → ℂ) (d : ℕ) (z : ℂ) :=
  MarkedIntegral.response (prior N) (fun U => density β k U * f U ^ d) f z / Z N β k

lemma bound {f : Torus.Field N → ℂ} (h : Continuous f) : MarkedIntegral.Bounded f := by
  obtain ⟨c,u⟩ := (isCompact_range h.norm).bddAbove
  exact ⟨h.measurable,max 0 c,le_max_left _ _,fun U => (u ⟨U,rfl⟩).trans (le_max_right _ _)⟩

lemma next_derivative (k : ℤ) (β : ℝ) {f : Torus.Field N → ℂ} (h : Continuous f) (d : ℕ) (z : ℂ) :
    HasDerivAt (generating k β f d) (generating k β f (d+1) z) z := by
  have a := (MarkedIntegral.derivative (MarkedIntegral.times (density_integrable β k)
    (bound (h.pow d))) (bound h) z).div_const (Z N β k)
  simp only [Pi.pow_apply,mul_assoc,← pow_succ] at a
  exact a

theorem entire_at (k : ℤ) (β : ℝ) {f : Torus.Field N → ℂ} (h : Continuous f) :
    Differentiable ℂ (generating k β f 0) := fun z => (next_derivative k β h 0 z).differentiableAt

lemma powers_deriv (k : ℤ) (β : ℝ) {f : Torus.Field N → ℂ} (h : Continuous f) (d : ℕ) :
    iteratedDeriv d (generating k β f 0) = generating k β f d := by
  induction d with
  | zero => exact iteratedDeriv_zero
  | succ d y =>
    rw [iteratedDeriv_succ,y]
    exact funext fun z => (next_derivative k β h d z).deriv

theorem raw_deriv (k : ℤ) (β : ℝ) {f : Torus.Field N → ℂ} (h : Continuous f) (d : ℕ) :
    iteratedDeriv d (generating k β f 0) 0 = expectation β k (fun U => f U ^ d) := by
  rw [powers_deriv k β h d]
  simp [generating,MarkedIntegral.response,expectation]

#print axioms bound
#print axioms next_derivative
#print axioms entire_at
#print axioms powers_deriv
#print axioms raw_deriv

end Physical

end YMCS.Marked.FiniteLevel.Flow
