import CircuitDominance
/-!
# Choose a single ordering of the links and sum the marginal charges along it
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

def bill (N : ℕ) (T U : Field L → Field M) (J : Laws L) : List (Links M) → ℝ
  | [] => 0
  | e :: es => marginal N e (blend (insert e es.toFinset) T U) (blend es.toFinset T U) J +
      bill N T U J es

lemma total_change (h : Lifts T U) (p : Index M N) (J : Laws L) (es : List (Links M)) :
    ‖value (blend es.toFinset T U) J p - value U J p‖ ≤ bill N T U J es := by
  induction es with
  | nil =>
    have a : blend ∅ T U = U := by ext; simp [blend]
    simp [a,bill]
  | cons e es ih =>
    rw [bill,List.toFinset_cons]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (value (blend es.toFinset T U) J p) _).trans
      (add_le_add (dominate p (blend_meas h _) (blend_meas h _) J e ?_) ih)
    intro x f v
    simp only [blend,mem_insert,v,false_or]

def Ordered (N : ℕ) (S : ℝ) (T U : Field L → Field M) (J : Laws L) :=
  ∃ es : List (Links M), es.toFinset = univ ∧ es.Nodup ∧
    bill N T U J es ≤ exp (S/32)*‖J.trace‖

theorem of_ordered (h : Lifts T U) (u : Ordered N S T U J) : Change N S T U J := by
  obtain ⟨es,a,_,b⟩ := u
  have w : blend univ T U = T := by ext; simp [blend]
  intro p
  have t := total_change h p J es
  rw [a,w] at t
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (t.trans b) le_rfl)

#print axioms of_ordered

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

