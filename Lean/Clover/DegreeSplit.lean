import DegreeSlots
/-!
# Lower monomials are obtained by filling unused slots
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

lemma slots (x y : ℝ) (h : m ≤ N) :
    (∏ i : Fin N, if i.val < m then x else y) = x^m*y^(N-m) := by
  induction N generalizing m with
  | zero => simp [show m = 0 by omega]
  | succ N ih =>
    rw [Fin.prod_univ_succ]
    cases m with
    | zero => simp [pow_succ']
    | succ m =>
      simp only [Fin.val_zero, Nat.succ_pos, ↓reduceIte, Fin.val_succ,
        Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
      rw [ih (by omega),pow_succ',mul_assoc]

abbrev Degrees (M : Shape) (N : ℕ) := Links M → Fin (N+1)

def lower (p : Degrees M N) (V W : Field M) :=
  ∏ e, soft (V e*(W e)⁻¹)^(p e).val

def fill (p : Degrees M N) (V Y : Field M) :=
  ∏ e, soft (V e*(Y e)⁻¹)^(N-(p e).val)

def chooseSlots (p : Degrees M N) (W Y : Field M) : Targets M N :=
  fun e i => if i.val < (p e).val then W e else Y e

lemma split (p : Degrees M N) (V W Y : Field M) :
    lens (chooseSlots p W Y) V = lower p V W * fill p V Y := by
  rw [lower,fill,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rw [← slots _ _ (Nat.le_of_lt_succ (p e).isLt)]
  refine prod_congr rfl fun i _ => ?_
  unfold chooseSlots
  split <;> rfl

theorem padded (e : TestAt N S I) (p : Degrees M N) (W Y : Field M) :
    ‖∫ V, ((lower p V W * fill p V Y:ℝ):ℂ)*I.a V ∂prior M‖ ≤ exp (S/8)*‖I.trace‖ := by
  simpa only [split] using lens_bound e (chooseSlots p W Y)

#print axioms padded

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
