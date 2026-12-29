import LoopTimeAuxCCTable
/-!
# Exact power tangent inequalities after removing the transfer cutoff
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

def tangent (g : T n → ℝ) (r : ℝ) (j : T n) : Prop :=
  j.val * r^(j.val-1) * (g (cyc n 1) - r*g 0) ≤ g j - r^j.val*g 0

lemma tangent_table (D : Table n) {r : ℝ} (hr : 0 ≤ r) (j : T n) :
    tangent (fun t => D.sum t.val) r j := by
  by_cases h : 0 < n
  · unfold tangent
    simp only [cyc_val,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
    exact table_tangent D hr (Nat.le_of_lt_succ j.isLt)
  have v : j = 0 := Fin.ext (by have d := j.isLt; simp; omega)
  simp [tangent,v]

lemma tangent_scaled (D : Table n) {r z : ℝ} (hr : 0 ≤ r) (hz : 0 < z) (j : T n) :
    tangent (fun t => D.sum t.val / z) r j := by
  have q := tangent_table D hr j
  unfold tangent at q ⊢
  simp only [← mul_div_assoc,← sub_div]
  exact div_le_div_of_nonneg_right q hz.le

theorem tangent_limit {p : Bool} {C : T n → ℂ} (m : Approximated p C)
    {z : ℂ} (h : 0 < z) {r : ℝ} (hr : 0 ≤ r) (j : T n) :
    tangent (fun t => (C t / z).re) r j := by
  obtain ⟨W,hW,y⟩ := m
  have lim (t : T n) : Tendsto (fun i => (W i t / z).re) atTop (𝓝 (C t / z).re) :=
    (Complex.continuous_re.tendsto _).comp ((y t).div_const z)
  refine le_of_tendsto_of_tendsto (((lim (cyc n 1)).sub ((lim 0).const_mul r)).const_mul _)
    ((lim j).sub ((lim 0).const_mul _)) (Eventually.of_forall fun i => ?_)
  obtain ⟨D,e⟩ := (hW i).table
  have q := Complex.pos_iff.mp h
  have f : z = (z.re:ℂ) := Complex.ext rfl q.2.symm
  simp only [e]
  conv_lhs => rw [f]
  conv_rhs => rw [f]
  simp only [Complex.div_ofReal_re,Complex.ofReal_re]
  exact tangent_scaled D hr q.1 j

end Aux
end Charge

#print axioms Charge.Aux.tangent_table
#print axioms Charge.Aux.tangent_scaled
#print axioms Charge.Aux.tangent_limit

end YMCS.Torus.WilsonLoop.Time
