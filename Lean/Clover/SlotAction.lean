import SlotCriterion
/-!
# Both path rules lift the same site frames at every depth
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

def Lifts (T U : Field L → Field M) :=
  Measurable T ∧ Measurable U ∧ ∀ g : Frames M, ∃ f : Frames L,
    (∀ V, T (Torus.rotate f V) = Torus.rotate g (T V)) ∧
      (∀ V, U (Torus.rotate f V) = Torus.rotate g (U V))

lemma same : Lifts (id : Field M → Field M) id :=
  ⟨measurable_id,measurable_id,fun g => ⟨g,fun _ => rfl,fun _ => rfl⟩⟩

lemma straight_eq (l : ℕ+) (g : Frames M) (V : Field (fine l M)) :
    Forest.straight l M (Torus.rotate (Slice.expand l M g) V) =
      Torus.rotate g (Forest.straight l M V) := by
  funext e
  rcases e with ⟨x,i⟩
  let w := YMCS.TreeQuotient.segment i l.val
  have f : (links V).endAt (Cells.start l x) w = Cells.start l (Torus.step x i) := by
    change Cells.start l x + YMCS.TreeQuotient.offset (Prediction.d _) (YMCS.TreeQuotient.segment i l.val) = _
    rw [YMCS.TreeQuotient.length]
    exact (Cells.aligned x i).symm
  change (links (Torus.rotate (Slice.expand l M g) V)).along (Cells.start l x) w = _
  rw [rotated_word,f]
  simp only [Slice.expand,Function.comp_apply,Cells.parent_start]
  rfl

lemma rules (l : ℕ+) (M : Shape) : Lifts (Vacuum.predict l M) (Forest.straight l M) := by
  refine ⟨Slice.meas_predict _ _,(Axes.straight _ _).1.measurable,fun g =>
    ⟨Slice.expand l M g,fun V => ?_,straight_eq _ _⟩⟩
  rw [Slice.covariance,Slice.corners_expand]

lemma compose {H : Shape} {R : Field M → Field H} (r : Lifts R R)
    (q : Lifts T U) : Lifts (R ∘ T) (R ∘ U) := by
  refine ⟨r.1.comp q.1,r.1.comp q.2.1,fun g => ?_⟩
  obtain ⟨f,a,_⟩ := r.2.2 g
  obtain ⟨h,b,c⟩ := q.2.2 f
  exact ⟨h,fun V => by rw [Function.comp_apply,b,a]; rfl,
    fun V => by rw [Function.comp_apply,c,a]; rfl⟩

lemma projected (l : ℕ+) (M : Shape) (j : ℕ) :
    Lifts (Axes.project l M j) (Axes.project l M j) := by
  induction j with
  | zero => exact same
  | succ j ih =>
    have a := rules l (Thermal.grid l M j)
    have b : Lifts (Forest.straight l (Thermal.grid l M j)) (Forest.straight l (Thermal.grid l M j)) :=
      ⟨a.2.1,a.2.1,fun g => by obtain ⟨f,_,u⟩ := a.2.2 g; exact ⟨f,u,u⟩⟩
    exact compose ih b

theorem both_paths (l : ℕ+) (M : Shape) (j : ℕ) :
    Lifts (predicted l (Axes.project l M j)) (Axes.project l M (j+1)) :=
  compose (projected _ _ _) (rules _ _)

#print axioms both_paths

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
