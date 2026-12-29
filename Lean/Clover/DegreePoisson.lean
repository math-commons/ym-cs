import DegreeRemainder
/-!
# A positive expansion in powers of the two-copy overlap
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

def order (β S : ℝ) := ⌈2*β*exp 1+10*S⌉₊

def weightP (β : ℝ) (i : ℕ) := exp (-(2*β)) * ((2*β)^i / i.factorial)

def localP (β : ℝ) (N : ℕ) (x : ℝ) :=
  ∑ i : Fin (N+1), weightP β i.val * x^i.val

lemma local_eq (β : ℝ) (N : ℕ) (x : ℝ) :
    localP β N x = exp (-(2*β))*polynomial N (2*β*x) := by
  rw [localP,Fin.sum_univ_eq_sum_range (fun i => weightP β i*x^i),polynomial,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [weightP,mul_pow]
  ring

lemma sum_weights (h : 0 ≤ β) (N : ℕ) :
    (∑ i : Fin (N+1), weightP β i.val) ≤ 1 := by
  have u := local_eq β N 1
  rw [mul_one] at u
  have s : ∑ i : Fin (N+1), weightP β i.val = localP β N 1 := by simp [localP]
  rw [s,u]
  refine (mul_le_mul_of_nonneg_left (poly_high N (by positivity)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,neg_add_cancel,Real.exp_zero]

theorem local_bound (h : 0 ≤ β) (S : ℝ) (g : SU) :
    let y := localP β (order β S) (soft g)
    0 ≤ y ∧ y ≤ Slice.factor β g ∧ Slice.factor β g ≤ 1 ∧
      Slice.factor β g - y ≤ exp (-(10*S)) := by
  have a : 0 ≤ 2*β*soft g := mul_nonneg (by positivity) (q_range _).1
  have e : Slice.factor β g = exp (-(2*β))*exp (2*β*soft g) := by
    rw [Slice.factor,← exp_add,soft]
    ring_nf
  have u := tail (S:=S) (N:=order β S) a (le_trans
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (q_range g).2) (exp_pos _).le) _) (Nat.le_ceil _))
  have q := exp_pos (-(2*β))
  have z : Slice.factor β g ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h (Signal.nonneg _)))
  dsimp only
  rw [local_eq,e]
  rw [e] at z
  refine ⟨mul_nonneg q.le (poly_low _ a),mul_le_mul_of_nonneg_left (poly_high _ a) q.le,z,?_⟩
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left u q.le).trans (mul_le_of_le_one_left
    (exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)))

#print axioms local_bound

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
