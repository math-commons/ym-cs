import BellLocal
/-!
# A unit-variance scale that fits arbitrarily many times inside the curvature interval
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

namespace Bell
variable {R h s a w : ℝ}

def unitStep (N : Shape) (k : ℤ) (x : ℝ) := 1 / √(fluctuation N k x)

lemma unit_pos (p : 0 < fluctuation N k x) : 0 < unitStep N k x :=
  one_div_pos.mpr (Real.sqrt_pos.mpr p)

lemma unit_speed (p : 0 < fluctuation N k x) :
    (unitStep N k x)^2 * fluctuation N k x = 1 := by
  rw [unitStep,div_pow,Real.sq_sqrt p.le,one_pow,one_div,inv_mul_cancel₀ p.ne']

lemma Summit.step_size (m : Summit N k β D x) :
    unitStep N k x ≤ margin β (spanFactor k D) x * (√(spend k D)/√(V N)) := by
  have v := Vpos N
  have z := spend_pos m.fee k
  have l := m.positive.1
  have t := m.positive.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [unitStep,div_pow,Real.sq_sqrt t.le,one_pow,mul_pow,div_pow,
    Real.sq_sqrt v.le,Real.sq_sqrt z.le]
  field_simp
  linarith only [m.bulk]

lemma Summit.step_ratio (m : Summit N k β D x) :
    unitStep N k x / x ≤ √(spend k D)/√(V N) := by
  have z := (half_pos m.base).trans_le m.sits.1
  rw [div_le_iff₀ z,mul_comm]
  exact m.step_size.trans (mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (sub_le_self _ (half_pos m.base).le)) (by positivity))

theorem Summit.foothold (m : Summit N k β D x) (e : 0 < R)
    (v : R*(√(spend k D)/√(V N)) ≤ 1) :
    chord N k x (R*(unitStep N k x/8)) ≤ R^2/4 := by
  have l := m.positive.1
  have d := unit_pos m.positive.2
  have f : R*(unitStep N k x/8) ≤ margin β (spanFactor k D) x/2 := by
    linarith only [l,mul_le_mul_of_nonneg_left m.step_size e.le,mul_le_mul_of_nonneg_left v l.le]
  refine (m.chord_bound (by positivity) f).trans ?_
  linarith only [congrArg (fun a => R^2*a) (unit_speed m.positive.2),sq_nonneg R]

#print axioms unit_pos
#print axioms unit_speed
#print axioms Summit.step_size
#print axioms Summit.step_ratio
#print axioms Summit.foothold
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
