import SeamInverse
/-!
# Projected spectral weights for every finite shifted transfer
One finite family gives all characters and all powers. The same proof
allows any count of sites per unit greater than or equal to two.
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
open Matrix YMCS.StripPrice.Cut ShortTrace
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {q L : ℕ} {H : ℤ → Matrix I I ℂ}
    {W : Shifts}

def shifted (H : ℤ → Matrix I I ℂ) (n : ℕ) (m : ℤ) :=
  Matrix.trace (H m * H 0 ^ (n-1))

lemma positive_weights {D : Mat I} (p : D.PosSemidef) :
    ∃ f, PositiveSum f ∧ ∀ t : ℕ, (f t : ℂ) = Matrix.trace (D ^ t) := by
  let F := frame p
  exact ⟨fun t => ∑ i, F.e i ^ t,⟨I,inferInstance,F.e,F.nn,fun _ _ => rfl⟩,
    fun t => (F.trace t).symm⟩

lemma Algebra.decompose (a : Algebra q H) (h : 2 ≤ L) :
    ∃ A : Fin q → ℕ → ℝ, (∀ s, PositiveSum (A s)) ∧
      ∀ t, 0 < t → ∀ m, shifted H (t*L) m = wave A t m := by
  choose A b r using fun s => positive_weights (a.hot s h)
  refine ⟨A,b,?_⟩
  intro t v m
  have z : 0 < t*L := Nat.mul_pos v (by omega)
  rw [shifted,← a.reassemble m (t*L-1),Matrix.trace_sum,wave]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.trace_smul,smul_eq_mul, r s t,← pow_mul,Nat.mul_comm L t,
    Nat.sub_add_cancel z,mul_comm]

def Transfer (L : ℕ) (W : Shifts) (x y : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (H : ℤ → Matrix I I ℂ),
    Algebra x H ∧ ∀ t, 0 < t → ∀ m, W t x y m = shifted H (t*L) m

theorem transfer_sectors (h : 2 ≤ L)
    (a : ∀ x y, 0 < x → 0 < y → Even x → Transfer L W x y) :
    ∃ A, Realizes W A := by
  have b (x y : ℕ) : ∃ A : Fin x → ℕ → ℝ, 0 < x → 0 < y → Even x →
      (∀ s, PositiveSum (A s)) ∧ ∀ t, 0 < t → ∀ m, W t x y m = wave A t m := by
    by_cases p : 0 < x ∧ 0 < y ∧ Even x
    · obtain ⟨I,f,d,H,z,w⟩ := a x y p.1 p.2.1 p.2.2
      obtain ⟨A,k,r⟩ := z.decompose h
      exact ⟨A,fun _ _ _ => ⟨k,fun t v m => (w t v m).trans (r t v m)⟩⟩
    exact ⟨0,fun s t u => (p ⟨s,t,u⟩).elim⟩
  choose A v using b
  exact ⟨A,fun x y p q e => (v x y p q e).1,
    fun t x y r p q e => (v x y p q e).2 t r⟩

end Momentum

#print axioms Momentum.positive_weights
#print axioms Momentum.Algebra.decompose
#print axioms Momentum.transfer_sectors

end FiveBox
end YMCS.Marked.FiniteLevel
