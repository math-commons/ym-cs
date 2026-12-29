import LoopMarkedValuation

/-!
# Quotients with a masked denominator invisible to the distinguished target
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} {d : (α →₀ ℕ) → ℕ}
    {v w : YMCS.Evaluation.Value (α →₀ ℕ)} {n : ℕ}
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    {X Y : Taylor α} {z u : ℂ}

open scoped Ring
include add zero

lemma Coincide.pow (h : Coincide d v w n X) (p : ℕ) :
    Coincide d v w n (X^p) := by
  induction p with
  | zero => rw [pow_zero]; exact coincident_one zero
  | succ p ih => rw [pow_succ]; exact ih.mul add h

lemma Coincide.inverse (h : Coincide d v w n X) (u : IsUnit X)
    (x : sample d w 0 X = 1) :
    Coincide d v w n X⁻¹ʳ := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have g : Coincide d v w j X⁻¹ʳ := fun i hi => ih i hi (hi.trans hj)
    have p := change_mul add (h.weaken hj.le) g
    rw [Ring.mul_inverse_cancel _ u,x,one_mul,changed,changed,h j hj,sub_self,zero_mul,
      zero_add,sample_one _ _ _ zero,sample_one _ _ _ zero,sub_self] at p
    exact sub_eq_zero.mp p.symm

lemma quotient (h : Coincide d v w n X) (k : Coincide d v w (n+1) Y)
    (u : IsUnit Y) (y₀ : sample d w 0 Y = 1) :
    Coincide d v w n (X * Y⁻¹ʳ - 1) ∧
    change d v w n (X * Y⁻¹ʳ - 1) = change d v w n X := by
  have g := k.inverse add zero u y₀
  have y : sample d v 0 Y⁻¹ʳ = 1 := by
    have t := congrArg (sample d v 0) (Ring.mul_inverse_cancel _ u)
    rw [sample_product _ _ _ add,sample_one _ _ _ zero] at t
    simp [k 0 (by omega),y₀] at t
    exact t
  refine ⟨(h.mul add (g.weaken (by omega))).sub (coincident_one zero),?_⟩
  rw [map_sub,change_mul add h (g.weaken (by omega)),y]
  simp [changed,g n (by omega),sample_one _ _ _ zero]

#print axioms Coincide.pow
#print axioms Coincide.inverse
#print axioms quotient
end YMCS.Torus.WilsonLoop.Marked.High

