import MomentSingle
/-!
# A two-time test using the short-time variance and both means
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
open ThinDisk
variable {n m j l r : ℕ}

variable {P Q u w v a b c : ℝ}

theorem feasible.separation (h : feasible (P-Q) (P*u-Q*w) c) (p : 0 < P)
    (s : c ≤ P*(v+u^2) - Q*w^2) :
    Q*(u-w)^2 ≤ (P-Q)*v := by
  have i := h.2.2.trans (mul_le_mul_of_nonneg_left s (h.1.trans h.2.1))
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [i]

variable {C : Spatial (spatial n m j)}

theorem compatible.separation (h : compatible l r n m j C)
    (p : 0 < P)
    (i : reading l r n m j (fun _ => 1) = P-Q)
    (e : reading l r n m j (fun X => (C.eval X).re) = P*u-Q*w)
    (s : reading l r n m j (fun X => (C.eval X).re ^ 2) ≤ P*(v+u^2) - Q*w^2) :
    Q*(u-w)^2 ≤ (P-Q)*v := by
  unfold compatible at h
  rw [i,e] at h
  exact h.separation p s

theorem forced (p : 0 < P)
    (i : reading l r n m j (fun _ => 1) = P-Q)
    (e : reading l r n m j (fun X => (C.eval X).re) = P*u-Q*w)
    (s : reading l r n m j (fun X => (C.eval X).re ^ 2) ≤ P*(v+u^2) - Q*w^2)
    (d : (P-Q)*v < Q*(u-w)^2) : wins l n m j (1/testPrice r) := by
  by_contra g
  exact d.not_ge ((of_failure C g).separation p i e s)

theorem mean_insufficient :
    ∃ a b c : ℝ, 0 < c ∧ c < a ∧ |b| < a ∧ ¬ feasible a b c := by
  refine ⟨1,1/2,1/8,?_⟩
  norm_num [feasible]

#print axioms feasible.separation
#print axioms compatible.separation
#print axioms forced
#print axioms mean_insufficient

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
