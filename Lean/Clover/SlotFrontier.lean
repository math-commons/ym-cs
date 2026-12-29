import SlotAbsorb
/-!
# Find a first violation or choose a global maximum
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

def Obstruction (a : ℕ → ℝ) (n : ℕ) (b : ℝ) (j : ℕ) :=
  j < n ∧ b < a j ∧ a (j+1) ≤ a j

lemma first_bad {a : ℕ → ℝ} {x : ℝ} (h₀ : x < a 0) (hn : a n ≤ x) :
    ∃ j, Obstruction a n x j ∧ a (j+1) ≤ x := by
  let P := fun j => a j ≤ x
  have d : ∃ j, P j := ⟨n,hn⟩
  have p : a (Nat.find d) ≤ x := Nat.find_spec d
  have y : Nat.find d ≤ n := Nat.find_min' d hn
  cases h : Nat.find d with
  | zero =>
    rw [h] at p
    exact (not_lt.mpr p h₀).elim
  | succ j =>
    have u : ¬ a j ≤ x := Nat.find_min d (show j < Nat.find d by omega)
    rw [h] at p
    exact ⟨j,⟨by omega,lt_of_not_ge u,p.trans (lt_of_not_ge u).le⟩,p⟩

lemma largest_bad {a : ℕ → ℝ} {x : ℝ} (h₀ : x < a 0) (hn : a n ≤ x) :
    ∃ j, Obstruction a n x j ∧ Signal.Peak n a j := by
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image (range (n+1)) a ⟨0,by simp⟩
  have t : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have m : ∀ i ≤ n, a i ≤ a j := fun i y => h i (mem_range.mpr (Nat.lt_succ_of_le y))
  have u := h₀.trans_le (m 0 (Nat.zero_le _))
  have e : j < n := t.lt_of_ne (fun eq => by subst j; exact not_lt.mpr hn u)
  exact ⟨j,⟨e,u,m _ e⟩,e,m⟩

def Change (N : ℕ) (S : ℝ) (T U : Field L → Field M) (J : Laws L) :=
  ∀ p : Index M N, ‖value T J p‖ ≤ ‖value U J p‖ + exp (S/32)*‖J.trace‖

#print axioms first_bad
#print axioms largest_bad

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

