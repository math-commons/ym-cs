import LoopStepWindingCorrection
/-!
# Matching sides with bounded link discrepancies and telescoping corner frames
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

namespace Winding

def mate (l n m i : ℕ) := if i = n then m else min (l*i) m

lemma mate_bound {l n m D : ℕ} (a : m ≤ l*n+D) (b : l*n ≤ m+D) (i : ℕ) (h : i ≤ n) :
    mate l n m i ≤ m ∧ mate l n m i ≤ l*i+D ∧ l*i ≤ mate l n m i+D := by
  have := Nat.mul_le_mul_left l h
  by_cases e : i = n
  · subst i
    simp [mate,a,b]
  rw [mate,if_neg e]
  omega

lemma mate_step {l n m D : ℕ} (a : m ≤ l*n+D) (b : l*n ≤ m+D) (i : ℕ) (h : i < n) :
    mate l n m i ≤ mate l n m (i+1) ∧ mate l n m (i+1) ≤ mate l n m i + (l+2*D) := by
  have u := mate_bound a b i h.le
  have v := mate_bound a b (i+1) h
  rw [Nat.mul_succ] at v
  refine ⟨?_,by omega⟩
  by_cases e : i+1=n
  · simpa [mate,e] using u.1
  rw [mate,if_neg h.ne,mate,if_neg e,Nat.mul_succ]
  omega

variable {G : Type} [Group G]

theorem framed (c p : ℕ → G) (n : ℕ) :
    ((List.range n).map (fun i => c i * p i * (c (i+1))⁻¹)).prod =
    c 0 * ((List.range n).map p).prod * (c n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.prod_append,List.prod_append,ih]
    simp [mul_assoc]

end Winding

end Step

#print axioms Step.Winding.mate_bound
#print axioms Step.Winding.mate_step
#print axioms Step.Winding.framed

end YMCS.Torus.WilsonLoop.Time
