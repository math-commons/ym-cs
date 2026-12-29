import WilsonRefinement
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
/-!
# An integrable contact majorant with no seam or mesh correction
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {S : ℕ} {v : ℤ → ℝ} {θ : ℝ}


def envelope (θ t : ℝ) := 20*Real.exp θ * (t ^ (-θ) + (1-t) ^ (-θ))

lemma integrable_envelope (lt : θ < 1) :
    IntegrableOn (envelope θ) (Set.Ioo 0 1) := by
  have y : IntervalIntegrable (fun t : ℝ => t ^ (-θ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have z : IntervalIntegrable (fun t : ℝ => (1-t) ^ (-θ)) volume 0 1 := by
    simpa using y.symm.comp_sub_left 1
  have g := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (y.add z)
  exact (show Integrable _ _ from g).const_mul _

lemma Cool.edge (q : Cool S θ v) {t : ℝ} (p : 0 < t) (i : ℤ) (a : 0 ≤ i)
    (h : 2*i ≤ S) (b : S*t ≤ (i:ℝ)+1) : v i ≤ 20*Real.exp θ * t^(-θ) := by
  have w := q.near i.toNat (by omega)
  rw [Int.toNat_of_nonneg a] at w
  rw [Real.rpow_neg_eq_inv_rpow,← one_div]
  refine w.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by unfold zoom; positivity) ?_ q.power.le) (by positivity))
  rw [zoom,div_le_div_iff₀ (by positivity) p,one_mul]
  simpa only [show (i.toNat:ℝ)=i by exact_mod_cast (Int.toNat_of_nonneg a)] using b

#print axioms envelope
#print axioms integrable_envelope
#print axioms Cool.edge
end YMCS.Torus.WilsonLoop.Profile
