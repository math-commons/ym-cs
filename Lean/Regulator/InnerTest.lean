import HaarGrid
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Test

variable {f g : Test M} (Y : Laws M)

theorem complex_difference (h : ∀ V, g.w V ≤ f.w V) :
    ‖f.signed Y - g.signed Y‖ ≤ f.variation Y - g.variation Y := by
  rw [signed,signed,← integral_sub (f.tested Y) (g.tested Y),variation,variation,
      ← integral_sub (f.weight Y.ia.norm) (g.weight Y.ia.norm)]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  exact Eventually.of_forall fun V => by
    dsimp only
    rw [← sub_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (h V)),mul_comm,mul_sub]

end Test

/-- The input on the core only controls densities relative to their own
value at the identity. R contains the common classical Boltzmann factor. -/
structure Core (Y : Laws M) (g : Test M) (R : Field M → ℝ) : Prop where
  int : Integrable R (prior M)
  compare : ∀ V, g.w V ≠ 0 →
    ‖Y.a V - R V • Y.a 1‖ ≤ R V * ‖Y.a 1‖ / 10 ∧
    Y.e V ≤ R V * (11 * Y.e 1 / 10) ∧
    Y.p V ≤ R V * (11 * Y.p 1 / 10)

namespace Core
variable {Y : Laws M} {g : Test M} {R : Field M → ℝ}

def size (g : Test M) (R : Field M → ℝ) := ∫ V, R V * g.w V ∂prior M

lemma scalar {F : Field M → ℝ} (h : Integrable F (prior M))
    (r : Integrable R (prior M)) (b : ℝ)
    (m : ∀ V, g.w V ≠ 0 → F V ≤ R V * b) :
    (∫ V, F V * g.w V ∂prior M) ≤ size g R * b := by
  rw [size,← integral_mul_const]
  refine integral_mono (g.weight h) ((g.weight r).mul_const _) fun V => ?_
  by_cases e : g.w V = 0
  · simp [e]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (m _ e) (g.lo _)

theorem signed (c : Core Y g R) :
    ‖g.signed Y - size g R • Y.a 1‖ ≤ size g R * ‖Y.a 1‖ / 10 := by
  have a := Y.ia.sub (c.int.smul_const (Y.a 1))
  rw [Test.signed,size,← integral_smul_const,
    ← integral_sub (g.tested Y) ((g.weight c.int).smul_const _),mul_div_assoc]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (scalar (g := g) a.norm c.int (‖Y.a 1‖/10) ?_)
  · exact Eventually.of_forall fun V => by
      dsimp only [Pi.sub_apply]
      rw [mul_comm (R V),mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (g.lo V),mul_comm]
  · intro V v
    rw [← mul_div_assoc]
    exact (c.compare V v).1

theorem real_pair (c : Core Y g R) :
    g.pure Y ≤ 11 * (size g R * Y.e 1)/10 ∧
    g.doubled Y ≤ 11 * (size g R * Y.p 1)/10 := by
  constructor
  · refine (scalar Y.ie c.int _ (fun V h => (c.compare V h).2.1)).trans_eq ?_
    ring
  · refine (scalar Y.ip c.int _ (fun V h => (c.compare V h).2.2)).trans_eq ?_
    ring

end Core

end
end YMCS.Torus.Vacuum.Comparison
