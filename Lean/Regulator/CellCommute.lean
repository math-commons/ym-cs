import CellChart
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

variable {f : Probe}

lemma same {g : Probe} (p : ∀ U, f.f U = g.f U) : f = g := by
  cases f
  cases g
  congr
  exact funext p

lemma block.next (h : block r d f) (w : e ≠ d) (k : ℕ) :
    block r d (expand r e k f) := by
  intro U V a
  have b (j : ℕ) (s : Bool) : f.f (view r j s e U) = f.f (view r j s e V) := by
    apply h
    intro x i p q
    have z : atRow r j s e x i d = x d := by simp [atRow,Ne.symm w]
    have u := a (atRow r j s e x i) i (z.le.trans p) (by simpa only [z] using q)
    simp only [view,u]
  simp only [expand,b]

lemma view_comm (w : d ≠ e) (j k r : ℕ) (b c : Bool) (U : Input) :
    view r k c e (view r j b d U) = view r j b d (view r k c e U) := by
  funext a
  have p : atRow r j b d (atRow r k c e a.1 a.2) a.2 =
      atRow r k c e (atRow r j b d a.1 a.2) a.2 := by
    funext i
    by_cases t : i = d
    · subst i; simp [atRow,w]
    simp only [atRow,if_neg t]
  simp only [view,p]
  split_ifs <;> rfl

theorem commute (w : d ≠ e) (j k r : ℕ) (f : Probe) :
    expand r d j (expand r e k f) = expand r e k (expand r d j f) := by
  apply same
  intro U
  simp only [expand,← prod_mul_distrib]
  rw [prod_comm]
  refine prod_congr rfl fun l _ => prod_congr rfl fun t _ => ?_
  simp only [view_comm w]
  ring

end Chart

end Bridge

end
end YMCS.Torus
