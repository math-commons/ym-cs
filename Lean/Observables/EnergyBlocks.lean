import EnergyAlternative
import HorizonMixing
import LateEmpty

/-!
# Positive-time words representing a reflected pair and its vacuum coordinate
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

def Room (P : Plan m) (B : ℝ) := 0 < B ∧ ∀ i, P.pos i 2 < B

lemma room (P : Plan m) : ∃ B, Room P B := by
  obtain ⟨x,h⟩ := (Set.finite_range fun i => P.pos i 2).bddAbove
  obtain ⟨B,t,p⟩ := ((eventually_gt_atTop x).and (eventually_gt_atTop 0)).exists
  exact ⟨B,p,fun i => (show P.pos i 2 ≤ x from h ⟨i,rfl⟩).trans_lt t⟩

def slab (P : Plan m) (B t : ℝ) := move (pair (move P t) P) B

lemma slab_upper (z : Upper P) (h : Room P B) (t : ℝ≥0) : Upper (slab P B t) := by
  have i := pair_inj (z.move_upper _ t.2) z
  refine ⟨fun _ _ e => i (add_right_cancel e),fun j => ?_⟩
  induction j using Fin.addCases with
  | left k =>
    simp only [slab,move,shift,pair,Fin.append_left,clock,if_true]
    exact add_pos (add_pos_of_pos_of_nonneg (z.2 _) t.2) h.1
  | right k =>
    simp only [slab,move,shift,pair,Fin.append_right,Function.comp_apply,clock,negateTime,if_true]
    linarith only [h.2 k]

def block (w : StateWord) (h : Room w.data B) (t : ℝ≥0) : StateWord :=
  ⟨_,_,slab_upper w.upper h t⟩

lemma sign_double (P : Plan m) : InfiniteBox.sign (pair P P) = 1 := by
  unfold InfiniteBox.sign pair
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  unfold parity
  split <;> simp

lemma sign_block (h : Room w.data B) (t : ℝ≥0) :
    InfiniteBox.sign (block w h t).data = 1 := sign_double w.data

lemma slab_mean (g : Theory l A φ) (h : Room w.data B) (t : ℝ≥0) :
    ⟪φ w,A.T t (φ w)⟫_ℂ = InfiniteBox.sign w.data * ⟪φ empty,φ (block w h t)⟫_ℂ := by
  rw [g.shifts.2,g.products.inner,g.products.inner,Cylinder.plane_mean]
  change InfiniteBox.sign w.data * plane l (pair (move w.data t) w.data) = _
  exact congrArg (InfiniteBox.sign w.data * ·)
    (plane_translate l (pair_inj (w.upper.move_upper _ t.2) w.upper) (clock B))

#print axioms room
#print axioms slab_upper
#print axioms sign_double
#print axioms sign_block
#print axioms slab_mean

end YMCS.Marked.InfiniteBox.Doubling
