import WilsonDomain
import MeasuredScalar
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.RootCount YMCS.MeanSeries
open YMCS.Vertices YMCS.OutputRow YMCS.RootSplit
variable {m H τ t β : ℝ} {U : Field (fine l M)} {V : Field M} {k : ℤ}
    (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

variable [LinearOrder (Free l M)]

def windowWidth (s : Scale l m H) (τ : ℝ) (k : ℤ) := cutoff s (price s τ k)

lemma width_pos (τ : ℝ) (k : ℤ) : 0 < windowWidth s τ k := cutoff_pos _ _

def Accounted (s : Scale l m H) (B : UnitWilson l M τ) (P : Parameters)
    (k : ℤ) (β : ℝ) (D : Window l M) (V : Field M) :=
  ∃ W : Form (Slice.bare l M τ energy V (B.center V)),
    Controls m H W ∧ Identifies D W P.t (P.δ/P.t) ∧
    ∀ (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure],
      accounts s W P k ν D (density β k) ∧
      accounts s W P k ν D (fun Z => (gauge β Z:ℂ)) ∧
      accounts s W P k ν D (fun Z => (paired β k Z:ℂ))

theorem accounts_at {P : Parameters} {B : UnitWilson l M τ} {q : ℝ}
    (b : FirstChart s τ B q) (a : Tuning s (price s τ k) P)
    (h : OutputUnits β l P.t) (v : Small q V) {D : Window l M}
    (d : ∀ W : Form (Slice.bare l M τ energy V (B.center V)),
      safe W P.t (P.δ/P.t) → Identifies D W P.t (P.δ/P.t)) :
    Accounted s B P k β D V := by
  obtain ⟨W,c,X,E,Y,x,e,y⟩ := joint s b v k h
  have j := d W (first_safe s W c a)
  exact ⟨W,c,j,fun μ _ =>
    ⟨accounts_of s W μ j a x (Slice.signed β k),
      accounts_of s W μ j a e (Slice.empty β),
      accounts_of s W μ j a y (Slice.doubled β k)⟩⟩

/-- Actual regulator. The width for standardized integration comes
before the shape. The output neighborhood still comes after the shape. -/
theorem first_actual (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ m H, ∃ s : Scale l m H,
    (∀ k, 0 < windowWidth s τ k) ∧
    ∀ (M : Shape) [LinearOrder (Free l M)], ∃ (B : UnitWilson l M τ) (Q : Set (Field M)),
      Q ∈ 𝓝 1 ∧ IsCompact Q ∧
      ∀ (k : ℤ) (β t : ℝ), 0 < t → t < windowWidth s τ k → OutputUnits β l t →
        ∃ (P : Parameters) (D : Window l M),
          Tuning s (price s τ k) P ∧ P.t = t ∧ P.δ = windowWidth s τ k ∧ P.u = P.δ ∧
          ∀ V ∈ Q, Accounted s B P k β D V := by
  obtain ⟨m,H,s,h⟩ := first_chart l hl ht
  refine ⟨m,H,s,width_pos s τ,?_⟩
  intro M _
  obtain ⟨B,q,b⟩ := h M
  obtain ⟨Q,hQ,c,k,d⟩ := first_windows s ht b
  refine ⟨B,Q,hQ,c,?_⟩
  intro i β t p w u
  obtain ⟨P,a,e,r,g⟩ := tune s p w
  obtain ⟨D,y⟩ := d P.t (P.δ/P.t)
  rw [← e] at u
  exact ⟨P,D,a,e,r,g.trans r.symm,fun V z => accounts_at s b a u (k V z) (y V z)⟩

end
end YMCS.Torus.Vacuum.Comparison
