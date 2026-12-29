import LocalSecond
import StationaryWilson

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

abbrev Scaled (l : ℕ+) (M : Shape) := Point (fine l M) (1/l.val)

def scaledSite (l : ℕ+) {M : Shape} (x : Site (fine l M)) : Scaled l M :=
  resize (1/(l.val:ℝ)) (locate x)

def anchor (l : ℕ+) (M : Shape) (i : Free l M) := scaledSite l i.val.1

lemma unit_step (x : Site (fine l M)) (i : Axis) :
    dist (scaledSite (M := M) l x) (scaledSite l (x + d _ i)) ≤ 1/l.val := by
  rw [scaledSite,scaledSite,Ward.Path.scaled (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (WilsonFree.step_len _ _)

def highShell (l : ℕ+) (α : ℝ) := RootCount.price 3 (α*(1/l.val)) 0

lemma shell_pos (l : ℕ+) {α : ℝ} (hp : 0 < α) : 0 < highShell l α := by
  have h := WilsonFree.price_pos (μ := α*(1/l.val)) (by positivity)
  unfold highShell RootCount.price
  unfold RootCount.price at h
  norm_num at h ⊢
  linarith

theorem high_shell {α : ℝ} (hp : 0 < α) (i : Free l M) :
    ∑ j, Real.exp (-α * dist (anchor l M i) (anchor l M j)) ≤ highShell l α := by
  let f (j : Free l M) := (j.val.2,YMCS.Ward.Path.offset i.val.1 j.val.1)
  have a : Function.Injective f := by
    intro x y e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (WilsonFree.offset_inj _ q) p)
  let d (j : Free l M) := dist (locate i.val.1) (locate j.val.1)
  have h := RootCount.shells (μ := α*(1/l.val)) (c := 0) (by positivity) d f a (by
    intro j s
    unfold d
    rw [add_zero,dist_comm]
    exact (actualGrid (fine l M)).axis _ _ _)
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j _
  rw [anchor,anchor,scaledSite,scaledSite,Ward.Path.scaled (by positivity)]
  unfold d
  congr 1
  ring

lemma displace_eq {U : Field (fine l M)} {X Y : Space2 l M} {z : Scaled l M} {R : ℝ}
    (h : ∀ i, dist (anchor l M i) z ≤ R → X i = Y i)
    (x : Site (fine l M)) (i : Axis) (a : dist (scaledSite l x) z ≤ R) :
    displace l M U X.ofLp (x,i) = displace l M U Y.ofLp (x,i) := by
  rw [displace,displace]
  split
  · rfl
  next b => rw [h ⟨(x,i),b⟩ a]


end
end YMCS.Torus.Vacuum.Slice
