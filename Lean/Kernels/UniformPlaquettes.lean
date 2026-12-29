import UniformByMatrices
import CellBound
import CellConditioned
import CellReference

/-! Original-link conclusions. The bound for an individual face has
no upper bound on any side length and no restriction on the depth. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Forest
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem uniform_plaquettes {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℤ,
      ∃ (m : ℕ) (α A : ℝ), 0 < m ∧ 0 < α ∧ 0 ≤ A ∧
        FaceEstimate l ht k m α A ∧ ∀ s : ℝ, 0 < s → FixedDefect l ht k m α s := by
  obtain ⟨L,h⟩ := uniform_by_matrices ht
  exact ⟨L,fun l o b e k => (h l o b e k).plaquettes b ht⟩

theorem uniform_unrestricted {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, Unrestricted l τ k := by
  obtain ⟨L,h⟩ := uniform_by_matrices ht
  exact ⟨L,fun l o b e k => (h l o b e k).unrestricted⟩

theorem uniform_excursion {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℤ,
      ∃ (m : ℕ) (α A : ℝ), 0 < m ∧ 0 < α ∧ 0 ≤ A ∧
        FaceEstimate l ht k m α A ∧ Excursion l ht k m α A := by
  obtain ⟨L,h⟩ := uniform_plaquettes ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨m,α,A,q,w,a,t,_⟩ := h l o b e k
  exact ⟨m,α,A,q,w,a,t,t.excursion (by omega) w a⟩

/-- Simultaneous all-scale bounds for the original positive histories
and total variation after conditioning on both families of caps. -/
theorem uniform_conditioned {τ : ℝ} (ht : 0 < τ) :
    ∃ D L : ℝ, 1 ≤ D ∧ ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℤ,
      ∃ (m : ℕ) (α A : ℝ), 0 < m ∧ 0 < α ∧ 0 ≤ A ∧
        FaceEstimate l ht k m α A ∧ (∀ s : ℝ, 0 < s → FixedDefect l ht k m α s) ∧
        Excursion l ht k m α A ∧ JointControl l ht k m α A D ∧
        ConditionalControl l ht k m α A D := by
  obtain ⟨L,h⟩ := uniform_plaquettes ht
  obtain ⟨D,b,v⟩ := uniform_noise
  refine ⟨max D 1,L,le_max_right _ _,?_⟩
  intro l o a c k
  obtain ⟨m,α,A,r,p,u,t,f⟩ := h l o a c k
  have g := t.control (by omega) p u (b.trans_le (le_max_left D 1))
    (fun s q => (v s q).trans (le_max_left _ _))
  exact ⟨m,α,A,r,p,u,t,f,t.excursion (by omega) p u,g,g.conditional⟩

theorem uniform_reference_trace {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, SignedReference l τ k := by
  obtain ⟨L,h⟩ := uniform_unrestricted ht
  exact ⟨L,fun l o b e k => (h l o b e k).reference⟩

end YMCS.Descent
