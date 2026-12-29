import SchurOrthogonal
/-!
# The genuine Schur history gives the real minimum on the full tree slice
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells
open YMCS.TreeQuotient
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} (r : Schur.History (fine l M) β C) (t : 0 < τ)
include r t

theorem joined_low (v : Fields M) (u : Fields (fine l M)) :
    metric (β/l.val) (Schur.step l M τ C) v v ≤ joined l M β τ C v u := by
  obtain ⟨hb,hc,_⟩ := Schur.history r
  rw [metric_self (Schur.pos_step t hc)]
  refine sum_le_sum fun i _ => ?_
  rw [Schur.physical hb t]
  exact Schur.bound t hc β _ _

theorem joined_center (v : Fields M) :
    ∃ u ∈ tree l M,
      joined l M β τ C v u = metric (β/l.val) (Schur.step l M τ C) v v := by
  choose a b c d using fun i => (Schur.real_minimum r t (angle_real v i)).1
  let u : Fields (fine l M) := fun i x j => (a i x j).re
  have e (i) : angle u i = a i := b i
  refine ⟨u,?_,?_⟩
  · intro i
    rw [e]
    exact c i
  rw [metric_self (Schur.pos_step t (Schur.history r).2.1)]
  refine sum_congr rfl fun i _ => ?_
  rw [e]
  exact d i

omit t in
theorem joined_blank (u : Fields (fine l M)) :
    joined l M β τ C 0 u = metric β C u u +
      penalty (β/l.val/τ) (predict l M u) (predict l M u) := by
  rw [joined_eq (Schur.history r).2.1,zero_sub]
  have e := penalty_energy (M:=M) (β/l.val/τ)
  rw [e.neg, e.symm _ (-_), e.neg,neg_neg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : Fields M →+ Fields (fine l M)} {W : H →+ Fields (fine l M)}

theorem joined_matched
    (s : ∀ y, T y ∈ tree l M)
    (a : ∀ y, joined l M β τ C y (T y) = metric (β/l.val) (Schur.step l M τ C) y y)
    (v : ∀ b ∈ tree l M, ∃ h, W h = b)
    (w : ∀ h, joined l M β τ C 0 (W h) = ‖h‖^2) :
    Matched (metric β C) (metric (β/l.val) (Schur.step l M τ C)) (fun y h => T y + W h) := by
  have hc := (Schur.history r).2.1
  have m (y) := (joined_eq (β:=β) (τ:=τ) hc y (T y)).symm.trans (a y)
  have z (y h) := (joined_low r t y (T y+W h)).trans_eq (joined_eq hc y (T y+W h))
  have f : Stationary (metric β C) (metric (β/l.val) (Schur.step l M τ C))
      (penalty (β/l.val/τ)) (predict l M) T W (tree l M) :=
    ⟨metric_energy hc, metric_energy (Schur.pos_step t hc), penalty_energy _,
      tree_meets hc, s, v, m, stationary_of_min (metric_energy hc) (penalty_energy _) m z,
      fun h => (joined_blank (τ:=τ) r (W h)).symm.trans (w h)⟩
  exact f.matched

#print axioms joined_low
#print axioms joined_center
#print axioms joined_blank
#print axioms joined_matched

end YMCS.Curvature.Block
