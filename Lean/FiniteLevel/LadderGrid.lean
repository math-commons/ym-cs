import LadderSums
/-!
# One fixed grid of ordinary comparisons initializes the full translated bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Ladder
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}

structure Size (r Q : ℕ) : Prop where
  even : Even Q
  scale : ∃ n : ℕ, Q = 2^n*2^n ∧ 128*(r+1) ≤ 2^n

lemma Size.large (h : Size r Q) : (128*(r+1))^2 ≤ Q := by
  obtain ⟨n,b,c⟩ := h.scale
  exact reach b c

lemma Size.two (h : Size r Q) : 2 ≤ Q := by
  apply le_trans _ h.large
  exact (show 2 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)

lemma Size.pos (h : Size r Q) : 0 < Q := two_pos.trans_le h.two

def Test (F : Logs) (r Q : ℕ) :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ widthAt r → 1 ≤ b → b ≤ widthAt r →
    Narrow F r (a*Q) (b*Q) ∧ Balance F Q a (b*Q)

lemma directional (S : System B l j) (h : Size r Q) (v : 0 < a) (z : 2 ≤ y)
    (p : Narrow (B.logs l j) r (a*Q) y) (k : Balance (B.logs l j) Q a y) :
    max (B.tailAt l j r Q (a*Q) y) (B.oddAt l j S.modes Q (a*Q) y) ≤ bound r 0 := by
  obtain ⟨n,j₁,o⟩ := h.scale
  refine max_le (omitted p h.pos h.large) (odd_modes p (fun i w => ?_) h.pos h.large)
  exact odd_bound S j₁ h.even v z k w p (by exact_mod_cast o)

theorem Test.start (v : Test (B.logs l j) r Q) (h : Size r Q) (S : System B l j) :
    OnGrid r (B.rate l j r S.modes) Q (bound r 0) := by
  intro a b i k u z
  obtain ⟨a₁,b₁⟩ := v a b i k u z
  obtain ⟨a₂,b₂⟩ := v b a u z i k
  exact max_le (directional S h i (h.two.trans (Nat.le_mul_of_pos_left _ u)) a₁ b₁)
    (directional S h u (h.two.trans (Nat.le_mul_of_pos_left _ i)) a₂ b₂)

#print axioms Size.large
#print axioms Size.two
#print axioms directional
#print axioms Test.start
end YMCS.Marked.FiniteLevel.Ladder
