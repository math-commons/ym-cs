import SlotClosed
/-!
# Closed-transport readings including a change on just one based circuit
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

def reading (U T : Field L → Field M) (J : Laws L) (p : Index M N) :=
  ∫ V, mean p (closed (U V) (T V)) * J.a V ∂prior L

lemma reading_eq {W : Field L → Field M} (h : Lifts T U)
    (a : Slice.Admitted J.a) (p : Index M N) :
    reading W T J p = value T J p := by
  simp only [reading,closed,invariant]
  exact equal h a p

def Direct (N : ℕ) (S : ℝ) (I : Laws M) :=
  ∀ p : Index M N, ‖reading id id I p‖ ≤ exp (S/16)*‖I.trace‖

lemma direct (a : Slice.Admitted I.a) (t : Direct N S I) : Single N S I := by
  intro p
  rw [← reading_eq (W:=id) same a p]
  exact t p

def Circuit (N : ℕ) (S : ℝ) (T U : Field L → Field M) (J : Laws L) :=
  ∀ (p : Index M N) (A : Finset (Links M)) (e : Links M), e ∉ A →
    ‖reading U (blend (insert e A) T U) J p - reading U (blend A T U) J p‖ ≤
      exp (S/64)*‖J.trace‖

theorem circuit (a : Slice.Admitted J.a) (h : Lifts T U)
    (c : Circuit N S T U J) : One N S T U J := by
  intro p A e u
  have t := c p A e u
  rw [reading_eq (hybrid h _) a,reading_eq (hybrid h _) a] at t
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add t le_rfl)

lemma only_one (U T : Field L → Field M) (A : Finset (Links M))
    (V : Field L) (e f : Links M) (h : f ≠ e) :
    closed (U V) (blend (insert e A) T U V) f = closed (U V) (blend A T U V) f := by
  simp only [closed_link,blend,mem_insert,h,false_or]

#print axioms reading_eq
#print axioms circuit
#print axioms only_one

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

