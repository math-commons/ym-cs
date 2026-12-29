import TwinScore
/-!
# The precise two-copy test holds at the microscopic input at every degree
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Comparison

lemma identify (β : ℝ) (k : ℤ) (n : ℕ) :
    pairing n (Laws.start N β k) =
      couple (radial n) β k (fun _ : Place N => true) := by
  simp only [pairing,couple,Laws.start,all,linked,↓reduceIte,radial,overlap,
    Pi.mul_apply,Pi.inv_apply]

theorem sharp (d : EvenBox N) (β : ℝ) (k : ℤ) (n : ℕ) :
    (pairing n (Laws.start N β k)).re ≤ ‖Z N β k‖^2 := by
  rw [identify]
  exact (Complex.re_le_norm _).trans (products _ _ _ d _)

theorem microscopic (d : EvenBox N) (β : ℝ) (k : ℤ) (n : ℕ) :
    TestAt n 0 (Laws.start N β k) := by
  rw [TestAt,zero_div,Real.exp_zero,one_mul]
  exact sharp d _ _ _

theorem squared_moments (d : EvenBox N) (β : ℝ) (k : ℤ) (n : ℕ) :
    ∑ t : YMCS.Level.PureGuard.Probe.Replica.Label N n, ‖YMCS.Level.PureGuard.Probe.Replica.amplitude (Laws.start N β k) t‖^2 ≤
      ‖Z N β k‖^2 := by
  have u := sharp d β k n
  rw [pairing_eq,Complex.ofReal_re] at u
  exact u

#print axioms microscopic
#print axioms squared_moments

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
