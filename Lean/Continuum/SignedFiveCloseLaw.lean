import SignedFiveCoreLaw
/-! Two signed evaluations on bounded products, before recentering. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

structure Nearby (β : ℝ) (k : ℤ) (x : Fin n → Site N)
    (J : (Field N → ℂ) → ℂ) (C u : ℝ) : Prop where
  raw : ∀ A : Fin n → Field N → ℂ, (∀ j, Box 7 (A j)) →
    ‖Torus.expectation β k (scatter x A)‖ ≤ C
  close : ∀ A : Fin n → Field N → ℂ, (∀ j, Box 7 (A j)) →
    ‖J (scatter x A) - Torus.expectation β k (scatter x A)‖ ≤ u

lemma Nearby.bound (g : Nearby β k x J C u) (d : u ≤ 1) (h : ∀ j, Box 7 (A j)) :
    ‖J (scatter x A)‖ ≤ C+1 := by
  have e := norm_sub_norm_le (J (scatter x A)) (Torus.expectation β k (scatter x A))
  linarith only [e,g.raw _ h,g.close _ h,d]

lemma scatter_outer (a : OuterBoxes k l c 7 n j q)
    (x : Fin n → Site q.sides) {A : Fin n → Field q.sides → ℂ}
    (h : ∀ i, Box 7 (A i)) (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t) :
    ‖outerMoment (beta 1 q.a) k t (scatter x A)‖ ≤ q.a^(j+1) := by
  let z := fun i => x i - pivot q.sides
  let H := fun i => shiftedTo (z i) (A i)
  have u (i) : shiftedTo (pivot q.sides-x i) (H i) = A i := by
    funext U
    have e := shift_back (z i) (A i) U
    rw [show pivot q.sides-z i-pivot q.sides = pivot q.sides-x i by unfold z; abel] at e
    exact e
  exact a H (fun i => pivot q.sides-x i) (fun i => by rw [u]; exact h i) t v

end YMCS.Marked.Shell.LocalPhase
end
