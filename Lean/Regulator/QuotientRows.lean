import QuotientDivide
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

def QuantumRow (p : Setup l τ k) (F : ℝ) (J : Laws M) (i : LawIndex)
    (X : OutputSeries M) :=
  ‖X‖ ≤ 2*Forest.count M*p.T ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ u : AngleBox M p.c,
    shiftRatio F k J i (expPoint p.t u.val) = c*Complex.exp (Scalar.value X u.val)

lemma actual_row {z : ℕ → Level} {v : Ledger z} {J : Laws (z n).grid}
    (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (bal : v.Balanced p.s₂ p.t p.L p.T n)
    (run : Recorded p.t p.c p.b k v n (z n) J) (i : LawIndex) :
    ∃ X, QuantumRow p (z n).coupling J i X := by
  obtain ⟨y,e,u⟩ := run
  have eq : y = v.rows n := eq_of_heq (Sigma.mk.inj e).2
  subst y
  let X := fun i => ∑ j, v.rows n i j
  have h (s) : ‖X s‖ ≤ Forest.count (z n).grid*p.T :=
    sum_paid _ (fun j => (boundNorm _ _).trans ((bal.1 n le_rfl s).1.1 j))
  obtain ⟨_,a,b⟩ := u i
  obtain ⟨_,d,c⟩ := u .empty
  refine ⟨X i-X .empty,?_,_,div_ne_zero a d,?_⟩
  · exact (norm_sub_le _ _).trans ((add_le_add (h i) (h .empty)).trans_eq (by ring))
  intro r
  have q := unit_box (r.property.trans w.small)
  have m := shift_law (F := (z n).coupling) i (det_present w r.property i) d
    (b _ r.property) (c _ r.property)
  rw [sum_value _ q,sum_value _ q] at m
  simp only [X,← Scalar.read _ _ q,map_sub] at m ⊢
  exact m

lemma rows_available (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (r : Along p (p.dataAt γ D)) (f : p.B ≤ F) (n : ℕ) (M : Shape) :
    ∃ J, ReadAt p γ D M F n J ∧ ∀ i, ∃ X, QuantumRow p F J i X := by
  obtain ⟨_,z,L,I,J,T,e,d,_,u,v,⟨s⟩⟩ := r.upper f n M
  subst M F
  exact ⟨J,⟨_,path_of_prefix u v le_rfl s⟩,actual_row w v s.run.tested⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
