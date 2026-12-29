import LoopTimeAuxCCFloor
import BeamDecay
/-!
# A first-date signal sufficient for positive-time survival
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

variable {m : ℕ → ℕ} {a : ℕ → ℝ} (B : ∀ i, Cube (m i)) {φ : ℕ → ℕ}
    {τ : Beam.Label → FiniteMeasure Band}

def jointHeat (τ : Beam.Label → FiniteMeasure Band) (t : ℝ) :=
  2 * heat (τ (true,false)) t + 3 * heat (τ (false,false)) t

def OneStep (B : ∀ i, Cube (m i)) (a : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ᶠ i in atTop, 2*Real.exp (-M*a i) ≤ jointArc (B i) (cyc (m i) 1)

lemma joint_at_zero (z : Beam.Joint B a φ τ) :
    jointHeat τ 0 = 2 := by
  have h := ((z.at_zero (true,false)).const_mul 2).add
    ((z.at_zero (false,false)).const_mul 3)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => (joint_zero (B (φ i))).symm)

lemma joint_at_date (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) {t : ℝ} (p : 0 < t) :
    Tendsto (fun i => jointArc (B (φ i)) (Beam.date (m (φ i)) (a (φ i)) t))
      atTop (𝓝 (jointHeat τ t)) :=
  ((z.rounded_limit B b u w (true,false) p).const_mul 2).add
    ((z.rounded_limit B b u w (false,false) p).const_mul 3)

theorem survival (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) {M : ℝ} (d : OneStep B a M)
    {t : ℝ} (p : 0 < t) : 2*Real.exp (-M*t) ≤ jointHeat τ t := by
  have v := (Beam.rounded b u w p).comp z.increasing.tendsto_atTop
  refine le_of_tendsto_of_tendsto (((v.const_mul (-M)).rexp).const_mul 2)
    (joint_at_date B z b u w p) ?_
  filter_upwards [z.increasing.tendsto_atTop.eventually d] with i h
  have q := joint_floor (B (φ i)) (Real.exp_pos _).le h
    (Beam.date (m (φ i)) (a (φ i)) t)
  rw [← Real.exp_nat_mul,mul_comm _ (-M * a (φ i)),mul_assoc] at q
  exact q

end Aux
end Charge

#print axioms Charge.Aux.joint_at_zero
#print axioms Charge.Aux.joint_at_date
#print axioms Charge.Aux.survival

end YMCS.Torus.WilsonLoop.Time
