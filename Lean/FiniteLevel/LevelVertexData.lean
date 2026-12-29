import LevelGroupParts
import SourceSeries
/-!
# The actual high-mode labels as complex coordinate words
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
def words (l : ℕ+) (M : Shape) : Group.Words (Free l M) (Label l M) where
  S a := supportAt a.val.2
  some a := by
    have h : 0 < deg a.val.2 := (Nat.zero_le _).trans_lt a.property
    exact ⟨_,mem_image_of_mem _ (slot_mem a.val.2 ⟨0,h⟩)⟩
  d a := deg a.val.2
  loc a j := (slotOf a.val.2 j).1
  color a j := (slotOf a.val.2 j).2
  mem a j := mem_image_of_mem _ (slot_mem a.val.2 j)

def price (s : Scale l m H) (t δ : ℝ) (q : ℕ) :=
  (5*δ/highRadius s) * (5*(δ/t))^q

def c (s : Scale l m H) (t δ : ℝ) (G : RootIndex l M → HighSeries l M) (a : Label l M) :=
  ((t^(surplus a.val.1))⁻¹ * (5*δ/scaleHigh s)^(deg a.val.2)) • entry a.val.2 (G a.val.1)

def Fixed (G : RootIndex l M → HighSeries l M) (q : ℕ) :=
  ∀ i, surplus i ≠ q → G i = 0

lemma weight (n : ℕ) : (n : ℝ)^2 * 4^n ≤ Real.exp (8*n) := by
  have a : (n:ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
  have b : 4 ≤ Real.exp 6 := by linarith [Real.add_one_le_exp 6]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) a 2)
    (pow_le_pow_left₀ (by norm_num) b n) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  push_cast
  ring

#print axioms words
#print axioms weight

end Vertex

end YMCS.Level.PureGuard
