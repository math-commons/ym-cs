import EnergyAdmissible

/-!
# Every active finite-rank clover plane has unbounded excited energies
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}

variable [CompleteSpace E]

open FiniteRead.Fusion (High)

theorem physical_moments (p : Scalar l r) (g : Theory l A φ)
    (e : Lower A s c) (w : StateWord) : PairMoments A s c (φ w) := by
  obtain ⟨U,a⟩ := Space.action g.products
  obtain ⟨_,_,o,z⟩ := scalar_gap p
  obtain ⟨B,q⟩ := room w.data
  exact ⟨_,_,_,give_gram g q s,admissible p a g o (z g) q e⟩

theorem doubles (p : Scalar l r) (g : Theory l A φ) : Doubles A :=
  fun _ _ h e => double_time g.products h (physical_moments p g e)

theorem high_iff (p : Scalar l r) (g : Theory l A φ) : High A ↔ Survives l := by
  constructor
  · intro h
    obtain ⟨x,v,m,_⟩ := h 1 one_pos 1 one_pos
    exact g.active.mp ⟨x,v,norm_ne_zero_iff.mp (m.trans_ne one_ne_zero)⟩
  intro h
  obtain ⟨_,_,o,z⟩ := scalar_gap p
  exact (doubles p g).high (g.active.mpr h) o (z g)

theorem energy (p : Scalar l r) (g : Theory l A φ) (h : Survives l) :
    (∀ t : ℝ≥0, 0 < t → ∀ c : ℝ, 0 < c → c ≤ 1 → ¬ Lower A t c) ∧
    (∀ t : ℝ≥0, 0 < t → 1 ≤ ‖(1 : E →L[ℂ] E)-A.T t‖) ∧
    (∀ W : Submodule ℂ E, FiniteDimensional ℂ W → ∃ x, excited A x ∧ x ∉ W) := by
  obtain ⟨_,_,o,z⟩ := scalar_gap p
  have b := (high_iff p g).mpr h
  exact ⟨fun _ i _ j e => (doubles p g).no_lower (g.active.mpr h) o (z g) i j e,
    fun _ i => b.norm i,fun W _ => b.infinite g W⟩

#print axioms physical_moments
#print axioms doubles
#print axioms high_iff
#print axioms energy

end YMCS.Marked.InfiniteBox.Doubling
