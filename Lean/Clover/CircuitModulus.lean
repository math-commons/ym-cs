import CircuitSelection
/-!
# The modulus of one normalized scalar coordinate costs only square root of degree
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

namespace Compressed
variable {b₁ : Fin N → Fin 5}

variable {L : Shape} {T : Field L → Field M}
open Signal

open SiteCut SiteCut.Paired.Axes
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial

namespace Based
open YMCS.LatticePaths
variable {U : Field L → Field M} {J : Laws L}

lemma total (g : SU) (N : ℕ) : ∑ q : Counts N, atom q g ^ 2 = 1 := by
  simpa [q_one,sq] using (resolve g g N).symm

lemma shortfall (g : SU) (N : ℕ) :
    2 - 2*soft g^N ≤ N*defect g := by
  induction N with
  | zero => simp
  | succ N ih =>
    have d := Signal.nonneg g
    have a := pow_le_one₀ (q_range g).1 (q_range g).2 (n:=N)
    have b : soft g = 1-defect g/2 := rfl
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [ih,mul_le_mul_of_nonneg_right a d,congrArg (· * soft g ^ N) b]

lemma difference_sum (g h : SU) (N : ℕ) :
    ∑ p : Counts N, (atom p g - atom p h)^2 = 2-2*soft (g*h⁻¹)^N := by
  simp only [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,total,← resolve]
  ring

theorem modulus (p : Counts N) (g h : SU) :
    |atom p g-atom p h| ≤ √((N:ℝ)*defect (g*h⁻¹)) := by
  have t := single_le_sum (s:=univ) (f:=fun p => (atom p g-atom p h)^2)
    (fun _ _ => sq_nonneg _) (mem_univ p)
  rw [difference_sum] at t
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (t.trans (shortfall _ _))

#print axioms modulus

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

