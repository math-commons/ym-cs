import SlotFrontier
/-!
# Failure forces a single exceptionally large scalar amplification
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

def ceiling (S : ℝ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :=
  exp (S/4) * ‖(RegularCover.observed l 1 k n β M).trace‖^2

def atScale (N : ℕ) (S : ℝ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) (j : ℕ) :=
  Change N S (predicted l (Axes.project l M j)) (Axes.project l M (j+1))
    (stage l k n β M (j+1))

lemma alarm (h : Small M N S) (s : 1024 ≤ S) (p : 0 ≤ β)
    {r : ℕ} (hr : 0 < r) (q : Signal.penalty M β r ≤ exp (S/32))
    (o : Obstruction (before N l k n β M) n (ceiling S l k n β M) j) :
    ¬ atScale N S l k n β M j := by
  intro c
  have y := sum_bound (by linarith only [s] : 0 ≤ S) h
    (stage l k n β M (j+1)) (measurable_p (project_ok l M j).1.measurable l)
    (project_ok l M (j+1)).1.measurable c
  erw [same_trace l k β M (show j+1 ≤ n from o.1)] at y
  exact not_le.mpr o.2.1 (absorb s (by unfold Signal.penalty; positivity) q
    (cost_nn _ _ _) o.2.2 (depth_uniform l N hr k p M o.1) y)

def Passing (N : ℕ) (S : ℝ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :=
  (∀ j, before N l k n β M (j+1) ≤ ceiling S l k n β M →
    j < n → atScale N S l k n β M j) ∨
  (∀ j, Signal.Peak n (before N l k n β M) j → atScale N S l k n β M j)

theorem no_alarm (h : Small M N S) (s : 1024 ≤ S) (p : 0 ≤ β)
    {r : ℕ} (hr : 0 < r) (q : Signal.penalty M β r ≤ exp (S/32))
    (d : SiteCut.EvenBox M) (t : Passing N S l k n β M) :
    TestAt N S (RegularCover.observed l 1 k n β M) := by
  rw [TestAt,← Signal.output]
  by_contra! bad
  have fine : before N l k n β M n ≤ ceiling S l k n β M :=
    (Signal.bound d N l k n β).trans (le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_exp_iff.mpr (by linarith only [s])))
  rcases t with t|t
  · obtain ⟨j,a,b⟩ := first_bad bad fine
    exact alarm h s p hr q a (t _ b a.1)
  obtain ⟨j,a,b⟩ := largest_bad bad fine
  exact alarm h s p hr q a (t _ b)

#print axioms no_alarm
#print axioms alarm

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
