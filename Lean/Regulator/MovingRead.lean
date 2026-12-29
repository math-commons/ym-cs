import MovingRows

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open Conversion
variable {s₀ z d₀ : ℝ} (hs : 0 ≤ s₀) (dr : s₀ ≤ r*(1/l.val))
  (T : Fields M) (V : SeriesMat l M)
  (f : Rows (rawMark l M) (rawMark l M) hr 1 (front T))
  (a₁ : KernelRows.Rows (geo l M hr) V d₀)
  (hz : 0 ≤ z)


variable (it : ConversionAt Angular.test (t/2) T) (hu : Box u) (hx : Box x)
  (he : Box (enter t u))

lemma gaussian_zero (v : InputValue M) :
    evaluate (atZero v l) (gaussian T V z i) = 0 := by
  have e (j : Slot l M) : evaluate (atZero v l) (Conversion.int j) = 0 := by
    rw [Conversion.int,atom_read,Conversion.atZero,TwoFields.point,Occurrence.point]
    rfl
  simp [gaussian,map_sum,matrixSlot,e]

include hu hx in
lemma both : Box (Sum.elim x u) := by
  rintro (j|j)
  · exact hx j
  exact hu j

include it in
lemma read_back (j : AngleSlot M) :
    evaluate (unitPoint (Sum.elim x u) (both u x hu hx)) (back T j) = (enter t u j:ℂ) := by
  rw [back,← front_real it u hu]
  exact YMCS.Jacobian.read_series Conversion.ext
    (row_norm _ _ _ _ (outer (l := l) (M := M) (le_refl 0))) _ hu
    (fun i => by rw [Conversion.ext,atom_read,unitPoint,Occurrence.point]; rfl) _

include f hs dr it he in
lemma read_base (F : OutputSeries M) :
    evaluate (unitPoint (Sum.elim x u) (both u x hu hx)) (subst F (back T)) =
      evaluate (unitPoint (enter t u) he) F :=
  YMCS.Jacobian.read_series _ (row_norm _ _ _ _ (back_rows hr hs dr T f))
    _ he (read_back u x T it hu hx) F

include f hs dr it in
theorem read_gaussian (O : Op l M)
    (ev : Jacobian.read (unitPoint (enter t u) he) V = mat O) :
    evaluate (unitPoint (Sum.elim x u) (both u x hu hx)) (gaussian T V z i) =
      ((z • O (vector x)) i.1 i.2:ℂ) := by
  have e (j : Slot l M) :
      evaluate (unitPoint (Sum.elim x u) (both u x hu hx)) (Conversion.int j) = (x j:ℂ) := by
    rw [Conversion.int,atom_read,unitPoint,Occurrence.point]
    rfl
  have g (j : Slot l M) :
      evaluate (unitPoint (enter t u) he) (V i j) = (O (pulse j.1 j.2) i.1 i.2:ℂ) :=
    congrArg (fun A => A i j) ev
  rw [gaussian,map_smul,map_sum]
  change z • _ = ((z * O (vector x) i.1 i.2 : ℝ):ℂ)
  rw [apply_op i O,Complex.ofReal_mul,Complex.ofReal_sum,Complex.real_smul]
  simp only [matrixSlot,map_mul,e,read_base hr u x hs dr T f it hu hx he,g,Complex.ofReal_mul]
  rfl
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
