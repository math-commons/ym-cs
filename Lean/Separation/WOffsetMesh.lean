import WOffsetFinite
/-! Explicit reflection length and time averaging scale for a single mesh displacement. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

variable {θ x c f : ℝ} {R h : ℤ} {L : ℕ}

lemma reflect_steps (p : 0 < |h|) (q : |h| ≤ R) :
    ∃ L : ℕ, 1 ≤ L ∧ (L:ℤ)*|h| ≤ R ∧ 1/(L:ℝ) ≤ 2*(|(h:ℝ)|/R) := by
  have w : 0 < (|(h:ℝ)|) := by exact_mod_cast p
  have d : |(h:ℝ)| ≤ R := by exact_mod_cast q
  let L := ⌊(R:ℝ)/|(h:ℝ)|⌋₊
  have z : 1 ≤ L := Nat.le_floor (by simpa using (one_le_div w).mpr d)
  have e : (L:ℝ) ≤ R/|(h:ℝ)| := Nat.floor_le (div_nonneg (w.le.trans d) w.le)
  refine ⟨L,z,by exact_mod_cast (le_div_iff₀ w).mp e,?_⟩
  have i := (div_lt_iff₀ w).mp (Nat.lt_floor_add_one ((R:ℝ)/|(h:ℝ)|))
  change (R:ℝ) < (L+1)*|(h:ℝ)| at i
  have l : (1:ℝ) ≤ L := by exact_mod_cast z
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (w.trans_le d)]
  nlinarith only [i,mul_le_mul_of_nonneg_right l w.le]

def exponent (θ : ℝ) := 1/(1+θ)

lemma factor_step (a : 0 ≤ θ) (p : 0 < x) :
    (x ^ exponent θ) ^ (1+θ) = x := by
  rw [← Real.rpow_mul p.le,exponent,div_mul_cancel₀ _ (by positivity),Real.rpow_one]

lemma smear_steps (p : 0 < f) (q : f ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 1/(n:ℝ) ≤ f ∧ (n:ℝ) ≤ 2/f := by
  let n := ⌈1/f⌉₊
  have a : (1:ℝ) ≤ 1/f := (one_le_div p).mpr q
  have h := a.trans (Nat.le_ceil _)
  have b : 1 ≤ n := by exact_mod_cast h
  refine ⟨n,b,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ p).mp (Nat.le_ceil _)
  · refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/f)).le.trans ?_
    rw [show 2/f = 1/f + 1/f by ring]
    exact add_le_add le_rfl a

#print axioms reflect_steps
#print axioms factor_step
#print axioms smear_steps

end YMCS.Torus.WilsonLoop.Time.Separation
