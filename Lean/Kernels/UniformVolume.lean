import UniformByMatrices
import MassCriterion

/-! The estimates use the original SU(2) Wilson regulator. The common
prefix charge comparison in the last implication remains an input. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem uniform_volume {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, PhysicalReduction l τ k := by
  obtain ⟨L,h⟩ := uniform_by_matrices ht
  exact ⟨L,fun l o b e k => (h l o b e k).physical b⟩

theorem uniform_bare_mass (k : ℤ) : BareMass k := by
  obtain ⟨L,h⟩ := uniform_volume (show (0:ℝ)<1 from zero_lt_one)
  obtain ⟨n,g⟩ := exists_nat_gt L
  let l : ℕ+ := ⟨2*n+33,by omega⟩
  have e : n ≤ l.val := by unfold l; simp; omega
  exact (h l ⟨n+16,by unfold l; simp; omega⟩ (by unfold l; simp)
    (lt_of_lt_of_le g (by exact_mod_cast e)) k).bare

theorem uniform_mass_of_matching {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℤ,
      ∃ (p : Setup l τ k) (m : ℕ+) (D C E K : ℝ), Reduction p m D C E K ∧
        (Matching p m D C E → UniformMass p) := by
  obtain ⟨L,h⟩ := uniform_volume ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨p,m,D,C,E,K,_,u⟩ := h l o b e k
  exact ⟨p,m,D,C,E,K,u,u.uniform⟩

end YMCS.Descent
