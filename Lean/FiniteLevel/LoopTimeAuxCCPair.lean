import LoopTimeAuxCCUnique
/-!
# Exact identification of the two labels for each limiting spin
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

theorem pair_arc (c : Cube n) (p : Bool) (j : T n) :
    (c.pick (p,false)).arc j = (c.pick (p,true)).arc j := by
  simp only [Channel.arc,Channel.value,Channel.sample,Cube.pick,Bool.false_eq_true,
    if_false,if_true,pair_reflection]

theorem joint_samples (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) (p : Bool) (j : ℕ) :
    heat (τ (p,false)) j = heat (τ (p,true)) j := by
  rcases j with _|r
  · rw [Nat.cast_zero]
    exact tendsto_nhds_unique ((z.at_zero (p,false)).congr
      (fun i => pair_arc (B (φ i)) p 0)) (z.at_zero (p,true))
  have h : 0 < ((r+1:ℕ):ℝ) := by positivity
  exact tendsto_nhds_unique ((z.rounded_limit B b u w (p,false) h).congr
    (fun i => pair_arc (B (φ i)) p (Beam.date _ (a (φ i)) _))) (z.rounded_limit B b u w (p,true) h)

theorem joint_pair (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) (p : Bool) :
    τ (p,false) = τ (p,true) :=
  heat_unique (joint_samples B z b u w p)

end Aux
end Charge

#print axioms Charge.Aux.pair_arc
#print axioms Charge.Aux.joint_samples
#print axioms Charge.Aux.joint_pair

end YMCS.Torus.WilsonLoop.Time
