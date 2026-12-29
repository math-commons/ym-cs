import CloverResponseUniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Integration by parts uses only positive relative couplings and vanishing endpoint data. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

variable {w w' w'' : ℝ → ℝ}

structure TestOn (t u : ℝ) (w w' : ℝ → ℝ) : Prop where
  deriv : ∀ x ∈ Set.uIcc t u, HasDerivAt w (w' x) x
  cont : ContinuousOn w' (Set.Ioi 0)
  left : w t = 0
  right : w u = 0

lemma interior (a : 0 < t) (b : 0 < u) : Set.uIcc t u ⊆ Set.Ioi (0:ℝ) :=
  fun _ e => lt_of_lt_of_le (lt_min a b) e.1

theorem parts (a : 0 < t) (b : 0 < u) (q : TestOn t u w w') {F G : ℝ → ℝ}
    (y : ∀ x ∈ Set.uIcc t u, HasDerivAt F (G x) x)
    (g : ContinuousOn G (Set.uIcc t u)) :
    (∫ x in t..u, G x * w x) = -(∫ x in t..u, F x * w' x) := by
  have j := intervalIntegral.integral_mul_deriv_eq_deriv_mul y q.deriv g.intervalIntegrable
    (q.cont.mono (interior a b)).intervalIntegrable
  rw [q.left,q.right,mul_zero,mul_zero,sub_zero,zero_sub] at j
  rw [j,neg_neg]

theorem smear_drive (r : Mesh 1) (k : ℤ) (a : 0 < t) (b : 0 < u) (q : TestOn t u w w') :
    (∫ x in t..u, drive r k x * w x) = -(∫ x in t..u, balance r k x * w' x) :=
  parts a b q (fun _ e => differential r k (interior a b e))
    fun _ e => (drive_cont r k (interior a b e)).continuousWithinAt

theorem smear_bend (r : Mesh 1) (k : ℤ) (a : 0 < t) (b : 0 < u)
    (q : TestOn t u w w') (d : TestOn t u w' w'') :
    (∫ x in t..u, bend r k x * w x) = ∫ x in t..u, balance r k x * w'' x := by
  rw [parts (F:=drive r k) a b q (fun _ e => bend_deriv r k (interior a b e))
    (fun _ e => (bend_cont r k (interior a b e)).continuousWithinAt),smear_drive r k a b d,
    neg_neg]

end YMCS.Marked.Replicas
end
