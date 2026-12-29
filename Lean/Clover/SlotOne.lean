import SlotAlarm
/-!
# Interpolate the deterministic observation one terminal link at a time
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

variable {U : Field L → Field M} {J : Laws L}

def blend (A : Finset (Links M)) (T U : Field L → Field M) :=
  fun X e => if e ∈ A then T X e else U X e

def One (N : ℕ) (S : ℝ) (T U : Field L → Field M) (J : Laws L) :=
  ∀ (p : Index M N) (A : Finset (Links M)) (e : Links M), e ∉ A →
    ‖value (blend (insert e A) T U) J p‖ ≤
      ‖value (blend A T U) J p‖ + exp (S/64)*‖J.trace‖

lemma summed (t : One N S T U J) (p : Index M N) (A : Finset (Links M)) :
    ‖value (blend A T U) J p‖ ≤ ‖value U J p‖ + A.card*(exp (S/64)*‖J.trace‖) := by
  induction A using Finset.induction_on with
  | empty =>
    have a : blend ∅ T U = U := by ext; simp [blend]
    simp [a]
  | @insert e A h ih =>
    rw [card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    linarith only [t p A e h,ih]

theorem one (d : Small M N S) (t : One N S T U J) :
    Change N S T U J := by
  intro p
  have e := summed t p univ
  have a : blend univ T U = T := by ext; simp [blend]
  rw [a,card_univ,← mul_assoc] at e
  refine e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  refine (mul_le_mul_of_nonneg_right d.linkCount (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show S/64+S/64=S/32 by ring]

#print axioms one

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
