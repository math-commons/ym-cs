import ShiftedBonds
/-!
# The order-q action and the shifted polynomial trace
The lifted spatial permutation acts before the temporal Haar integration.
There is no choice of translations on the auxiliary factor space.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Board
open Matrix MeasureTheory WilsonSlice Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]
open Transport
variable {d : Steps S} {p : Equiv.Perm S}

open Momentum
structure Drift (d : Steps S) (q : ℕ) where
  pos : 0 < q
  map : ℤ → Equiv.Perm S
  zero : map 0 = Equiv.refl _
  add : ∀ m n, map (m+n) = (map m).trans (map n)
  cycle : Function.Periodic map (q:ℤ)
  moves : ∀ m, Admits d (map m)

namespace Drift
variable {q : ℕ} {β : ℝ} {φ : ℂ → ℂ} {F : AllMat (Row S) → Mat J}
    (w : Drift d q)

omit [Fintype S] [DecidableEq S] in
lemma negative (m : ℤ) : w.map (-m) = (w.map m).symm := by
  ext x
  apply (w.map m).injective
  rw [Equiv.apply_symm_apply]
  change ((w.map (-m)).trans (w.map m)) x = _
  rw [← w.add,neg_add_cancel,w.zero]
  rfl

def action (f : Amplifies φ F) : Motion q (sides S) J where
  shift m := pull (w.map m)
  spin m := F (turn (perm (w.map m))ᴴ)
  zero := by intro X; rw [w.zero]; rfl
  add := by intro m n X; rw [w.add]; rfl
  period := by intro m; simp only [w.cycle m]
  cont _ := pull_cont _
  law _ := pull_law _
  multiply := by
    intro m n
    rw [w.add,← perm_add,conjTranspose_mul,turn_multiply,f.send]
  adjoint := by
    intro m
    rw [← f.adj,← turn_star,w.negative,← perm_star]
  cycle := by intro m; simp only [w.cycle m]

theorem equivariant (p : 0 ≤ β) (j : ℕ) (f : Amplifies φ F) :
    Equivariant (w.action f) (model d p j f) := by
  refine ⟨w.pos,?_,fun m X => (w.moves m).layer p j f X,?_⟩
  · intro X
    simp only [model,action,w.zero,perm_zero,conjTranspose_one,turn_one,
      Matrix.smul_mul,← f.send,Matrix.mul_one]
  intro m
  exact ⟨_,line_law (w.map m),fun Y X v => (w.moves m).bond p j f Y X v⟩

theorem transfer (p : 0 ≤ β) (j : ℕ) (f : Amplifies φ F) {L y : ℕ} {W : Shifts}
    (l : 0 < L)
    (h : ∀ t, 0 < t → ∀ m, W t q y m =
       cylinder (w.action f) (model d p j f) (t*L) m) : Transfer L W q y :=
  (w.equivariant p j f).transfer l h

end Drift
end Board

#print axioms Board.Drift.negative
#print axioms Board.Drift.equivariant
#print axioms Board.Drift.transfer

end FiveBox
end YMCS.Marked.FiniteLevel
