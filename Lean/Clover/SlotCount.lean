import SlotExact
/-!
# Dimension and link count fit the same logarithmic budget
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

lemma rank_log (hb : 2 ≤ β) (hp : 0 ≤ σ) (h : N ≤ degree β) :
    log ((N:ℝ)+1) ≤ linkCost 1 σ β := by
  have e : 1 ≤ β := by linarith
  have p := zero_lt_one.trans_le e
  have a := (show (N:ℝ) ≤ degree β by exact_mod_cast h).trans (sandwich hb).2
  have b := one_le_pow₀ e (n:=11)
  have y : (N:ℝ)+1 ≤ β^12 := by
    rw [show β^12 = β^11*β by ring]
    nlinarith only [a,b,mul_le_mul_of_nonneg_left hb (zero_le_one.trans b)]
  refine (Real.log_le_log (by positivity) y).trans ?_
  rw [Real.log_pow,linkCost]
  push_cast
  linarith only [hp]

structure Small (M : Shape) (N : ℕ) (S : ℝ) : Prop where
  wordCount : (Fintype.card (Index M N):ℝ) ≤ exp (S/64)
  linkCount : (Fintype.card (Links M):ℝ) ≤ exp (S/64)

lemma count (hb : 2 ≤ β) (hp : 0 ≤ σ) (h : N ≤ degree β)
    (t : (Fintype.card (Links M):ℝ) * linkCost 1 σ β ≤ S/512) :
    Small M N S := by
  have a : 1 ≤ linkCost 1 σ β := by
    unfold linkCost
    linarith only [hp,Real.log_nonneg (by linarith only [hb] : 1 ≤ β)]
  have d := (le_mul_of_one_le_right (Nat.cast_nonneg _) a).trans t
  constructor
  · rw [rank]
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_exp,Real.log_pow,Real.log_pow]
    push_cast
    have u := (mul_le_mul_of_nonneg_left (rank_log hb hp h) (Nat.cast_nonneg _)).trans t
    linarith only [u,d,Nat.cast_nonneg (α:=ℝ) (Fintype.card (Links M))]
  linarith only [Real.add_one_le_exp (S/64),d,Nat.cast_nonneg (α:=ℝ) (Fintype.card (Links M))]

#print axioms count

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

