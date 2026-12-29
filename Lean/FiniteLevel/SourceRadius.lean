import SourceSubsets
/-!
# An explicit disk controlled by the number of perturbed faces
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

def relative (c : ℝ) (n : ℕ) := 1/(16 * exp c * max 1 (n:ℝ))
def radius (β c : ℝ) (n : ℕ) := relative c n * (β/2)

lemma relative_pos (c : ℝ) (n : ℕ) : 0 < relative c n := by unfold relative; positivity

lemma relative_le (a : 0 ≤ c) (n : ℕ) : relative c n ≤ 1 := by
  exact one_div_le_one_div_of_le one_pos (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤16)
      (Real.one_le_exp_iff.mpr a)) (le_max_left _ _)) |>.trans (by norm_num)

lemma radius_pos (b : 0 < β) (c : ℝ) (n : ℕ) : 0 < radius β c n :=
  mul_pos (relative_pos _ _) (half_pos b)

lemma budget (c : ℝ) (n : ℕ) :
    (1 + relative c n * (exp c * 4))^n - 1 ≤ 1/3 := by
  let t := relative c n * (exp c * 4)
  have a : 0 ≤ t := mul_nonneg (relative_pos _ _).le (by positivity)
  have g : (n:ℝ) * t ≤ 1/4 := by
    unfold t relative
    have e := le_max_right (1:ℝ) (n:ℝ)
    have f : 0 < max 1 (n:ℝ) := by positivity
    field_simp
    linarith
  have y : (1+t)^n ≤ exp (1/4) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr g)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _
  change (1+t)^n - 1 ≤ _
  have w := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  linarith only [y,w]

theorem disk_delta (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (h : ‖z‖ ≤ radius β c S.card) :
    Controlled β k (1/3) (total S z - 1) :=
  fun L => (change_bound d b p w (relative_pos _ _) (relative_le w.1 _) h S L).trans
    (budget _ _)

#print axioms relative_le
#print axioms radius_pos
#print axioms budget
#print axioms disk_delta

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
