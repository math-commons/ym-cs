import ResizedSpectrum
import HessianDensity
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving
variable {Z : SeriesMat l M} {T₀ : Op l M} {Λ θ L D₀ : ℝ}

def ReadsForms (E : Branch l M β τ A) (b m H : ℝ) (Z : SeriesMat l M) :=
  ∀ v : AngleSlot M → ℝ, ∀ hv : Propagation.Box v,
    ∃ W : Form (leftAction E (atField b v)),
      Controls m H W ∧ YMCS.Jacobian.read (unitPoint v hv) Z = mat W.op

def ReadsRoots (E : Branch l M β τ A) (b m H : ℝ) (Z V : SeriesMat l M) :=
  ∀ v : AngleSlot M → ℝ, ∀ hv : Propagation.Box v,
    ∃ W : Form (leftAction E (atField b v)),
      Controls m H W ∧ YMCS.Jacobian.read (unitPoint v hv) Z = mat W.op ∧
      YMCS.Jacobian.read (unitPoint v hv) V = mat (HighForm.root W.symm)

theorem read_on_disk {V : SeriesMat l M} (hm : 0 < m) (hh : 0 < H)
    (f : ReadsForms E b m H Z) (u : RootSum H Z V) : ReadsRoots E b m H Z V := by
  intro v hv
  obtain ⟨W,c,e⟩ := f v hv
  exact ⟨W,c,e,read_root W.op _ u e W.symm c hm hh⟩

def halfWidth (s : Layer t) := s.σ*(s.b/4)*t

def InsideDisk (w : Allowance) (b : ℝ) :=
  ∀ {N : Shape} {v : AngleSlot N → ℝ}, Propagation.Box v → lift (atField b v) ∈ region N w

lemma inside_down {w : Allowance} (h : InsideDisk w b) (p : 0 < d)
    (e : d ≤ b) : InsideDisk w d := by
  intro N v hv
  have a := p.trans_le e
  have z := h (scale_box v hv (div_pos p a) ((div_le_one a).mpr e))
  rwa [← radial_at,mul_div_cancel₀ _ a.ne'] at z

lemma disk_shrink (w : Allowance) (p : 0 < b) (v : 0 < d) :
    ∃ z : ℝ, 0 < z ∧ z ≤ d ∧ InsideDisk w (b*z) := by
  obtain ⟨y,g,e,f⟩ := close_window (half_pos w.real) (mul_pos p v)
  refine ⟨y/b,div_pos g p,(div_le_iff₀ p).mpr (by rwa [mul_comm]),?_⟩
  rw [mul_div_cancel₀ _ p.ne']
  exact fun h => fits_region (f h)

lemma width_pos (s : Layer t) (h : 0 < t) : 0 < halfWidth s :=
  mul_pos (mul_pos s.factor (div_pos s.input (by norm_num))) h

end
end YMCS.Torus.Vacuum.Slice.Continuation
