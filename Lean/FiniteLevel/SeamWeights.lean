import ScalarSeams
/-!
# Character sums in both normalizations
Zero extension and choice of representatives match the dyadic projection.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Projection
variable {B : Schedule} {l j t x y q n M V : ℕ} {A : Sectors} {W : Shifts}
    {U : Modes}

def extend {q : ℕ} (a : Fin q → ℕ → ℝ) (t i : ℕ) := if p : i < q then a ⟨i,p⟩ t else 0

lemma Labels.nn (v : Labels B l j A U) (p : 0 < t) (a : 0 < x) (b : 0 < y)
    (e : Even x) : ∀ i, 0 ≤ extend (A x y) t i := by
  obtain ⟨T,d,_⟩ := v x y a b e
  intro i
  unfold extend
  split
  · exact cell_nn d p _
  exact le_rfl

lemma Resolution.extend_sum (h : Resolution (B.logs l j) W A)
    (p : 0 < t) (a : 0 < x) (b : 0 < y) (e : Even x) :
    ∑ i ∈ range x, extend (A x y) t i = primed (B.logs l j) (t,x,y) := by
  rw [← Fin.sum_univ_eq_sum_range,← h.total t x y p a b e]
  simp [extend]

lemma Labels.odd (v : Labels B l j A U) (a : 0 < x) (b : 0 < y)
    (e : Even x) (i : ℕ) (p : i ∈ U x y) :
    ∃ s, s < x ∧ Odd s ∧ B.scaledWeights l j x y i ≤ extend (A x y) 1 s := by
  obtain ⟨T,d,r⟩ := v x y a b e
  rw [r] at p
  exact ⟨(T i).val,(T i).isLt,p,by simpa [extend] using below d i⟩

lemma wave_eq (a : Fin q → ℕ → ℝ) (t : ℕ) (m : ℤ) :
    ∑ i ∈ range q, (extend a t i:ℂ) * angle q (i*m) = wave a t m := by
  rw [← Fin.sum_univ_eq_sum_range,wave]
  simp [extend]

lemma Resolution.trace (h : Resolution (B.logs l j) W A)
    (p : 0 < t) (a : 0 < x) (b : 0 < y) (e : Even x)
    (d : M*V ∣ 2^n) (r : M*V = x) (m : ℤ) :
    Projection.trace (canonical d) (extend (A x y) t) m = W t x y m := by
  simp only [Projection.trace,canonical,r]
  rw [wave_eq,h.read t x y p a b e]

end Momentum

#print axioms Momentum.Labels.nn
#print axioms Momentum.Resolution.extend_sum
#print axioms Momentum.Labels.odd
#print axioms Momentum.wave_eq
#print axioms Momentum.Resolution.trace

end FiveBox
end YMCS.Marked.FiniteLevel
