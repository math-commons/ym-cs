import MatrixDilation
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
open YMCS.SpectralRows

def PowersAt (l : ℕ+) (m H r D : ℝ) (ha : 0 ≤ α) (K θ : ℝ) :=
  ∀ {M : Shape} (T : Op l M), T.IsSymmetric → HighForm.Series.Bounds T m H →
    Moment (anchor l M) T r D →
    ∀ n : ℕ, YMCS.KernelRows.Rows (geo l M ha)
      (unitMat (HighForm.Series.step T H)^n) (K*θ^n)

theorem powers_at (l : ℕ+) (g : 0 < r) (hm : 0 < m) (hh : 0 < H)
    (le : m ≤ H) (d₀ : 0 ≤ D) :
    ∃ α K θ, ∃ ha : 0 < α, α ≤ r ∧ 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      PowersAt l m H r D ha.le K θ := by
  let η := HighForm.Series.rate m H
  obtain ⟨θ,e,h⟩ := exists_between (HighForm.Series.below hm hh)
  have a : 0 ≤ η := HighForm.Series.low hh le
  have z := a.trans e.le
  obtain ⟨n,w⟩ := choosePower (by positivity : 0 < 3*(1+H⁻¹*D)) a e
  let α := min r ((r/2)/(n+1:ℝ))
  have p : 0 < α := lt_min g (by positivity)
  have j : ((n:ℝ)+1)*(2*α) ≤ r := by
    have u : α * (n+1:ℝ) ≤ r/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  refine ⟨α,3*highShell l α,θ,p,min_le_left _ _,mul_pos (by norm_num) (shell_pos l p),
    z,h,?_⟩
  exact fun T sy b k => physical_powers p T sy b hh le d₀ k j z w

def added (H K : ℝ) (d : ℝ) := H⁻¹ * (d*K)
def roomFor (H L K θ d : ℝ) := θ + L*added H K d ≤ (θ+1)/2

theorem choose_room (H L K : ℝ) (w : θ < 1) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ d, 0 < d → d ≤ a → roomFor H L K θ d := by
  let f := fun x => θ + L*added H K x
  have g : Continuous f := by unfold f added; fun_prop
  have h : f 0 < (θ+1)/2 := by simp [f,added]; linarith
  obtain ⟨e,p,k⟩ := Metric.mem_nhds_iff.mp ((g.tendsto 0).eventually (ge_mem_nhds h))
  refine ⟨_,lt_min (half_pos p) one_pos,min_le_right _ _,fun d pd le => k ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos pd]
  exact (le.trans (min_le_left _ _)).trans_lt (half_lt_self p)

end
end YMCS.Torus.Vacuum.Slice.Continuation
