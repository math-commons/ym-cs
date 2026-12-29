import LoopStepRectangleLaw
/-!
# Uniform mesh estimate after subtraction of any constant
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

namespace Step
open Reference Vacuum.Forest

namespace Creutz
variable {n r q m : ℕ} {f : ℕ → ℝ} {K : ℝ}

lemma diff_sub (b : ℝ) (p : 0 < m) :
    diff q (fun i => f i - b) m r = diff q f m r := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp only [diff]
      ring
    rw [diff,ih (by omega),ih (by omega)]
    rfl

theorem Spectral.centered (s : Spectral n f) (b : ℝ) (p : 0 < m)
    (e : r+(q+1)*(2*m) ≤ n) (a : ∀ i, r ≤ i → i ≤ r+(q+1)*(2*m) → |f i - b| ≤ K) :
    let g := fun i => f i - b
    0 ≤ diff 1 g (2*m) (r+q*m) ∧ diff 1 g (2*m) (r+q*m) ≤
      (2/((q:ℝ)+1))^(2*m) * K := by
  dsimp
  obtain ⟨u,v⟩ := s.mesh e
  have w := diff_bound (f:=fun i => f i-b) a
  rw [diff_sub _ (by omega)] at w ⊢
  rw [div_pow,div_mul_eq_mul_div]
  refine ⟨u,(le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact v.trans ((le_abs_self _).trans w)

end Creutz

end Step

#print axioms Step.Creutz.diff_sub
#print axioms Step.Creutz.Spectral.centered

end YMCS.Torus.WilsonLoop.Time
