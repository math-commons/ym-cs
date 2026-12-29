import LoopTimeAuxCCWindow
/-!
# Price of controlling an initial window from a rounded positive date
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

variable (y : Beam.Label)

def SmallWindow (a : ℕ → ℝ) (φ : ℕ → ℕ) (y : Beam.Label) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    ∀ j : T (m (φ i)), a (φ i)*j.val ≤ δ →
      |((B (φ i)).pick y).arc j - ((B (φ i)).pick y).arc 0| ≤ L+ε

def windowPrice (C : Channel n) (a t : ℝ) :=
  max (C.arc 0 - C.arc (Beam.date n a t)) 0 +
    12*(a*(Beam.date n a t).val)/(a*n)

lemma window_limit (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) {t : ℝ} (p : 0 < t) :
    Tendsto (fun i => windowPrice ((B (φ i)).pick y) (a (φ i)) t)
      atTop (𝓝 (max (heat (τ y) 0 - heat (τ y) t) 0)) := by
  have h := (z.at_zero y).sub (z.rounded_limit B b u w y p)
  have v := (Beam.rounded b u w p).comp z.increasing.tendsto_atTop
  have r := (h.max (tendsto_const_nhds (x:=0))).add
    ((v.const_mul 12).div_atTop (w.comp z.increasing.tendsto_atTop))
  rw [add_zero] at r
  exact r

lemma by_window (C : Channel n) {a t : ℝ} (b : 0 < a) (w : t ≤ a*n)
    (p : 0 < t) (v : a < t/2) (j : T n) (h : a*j.val ≤ t/2) :
    |C.arc j - C.arc 0| ≤ windowPrice C a t :=
  window_bound C b (p.trans_le w) j (Beam.date n a t)
    (h.trans ((show t/2 ≤ t-a by linarith).trans (Beam.steps b p w).1))

end Aux
end Charge

#print axioms Charge.Aux.window_limit
#print axioms Charge.Aux.by_window

end YMCS.Torus.WilsonLoop.Time
