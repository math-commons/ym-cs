import PathControl
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

variable {T : ℝ}

theorem uniform_grid (l : ℕ+) (hd : 0 ≤ d) (a : 0 < θ) (b : θ ≤ 1) (z : 0 ≤ T) :
    ∃ α δ C : ℝ, 0 < α ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ {r : ℝ} (h : 0 < r), r ≤ α → ∀ {t : ℝ}, 0 < t → t ≤ δ →
        Tests l h t d θ T → ∀ k : ℤ, Grid l h t k (k.natAbs*C) := by
  obtain ⟨s,K,p,k,v⟩ := path_free_inverse l hd a b
  obtain ⟨N,f⟩ := mesh_exists (2*K) T
  let δ := 1/4/(K*(T+1))
  refine ⟨s,δ,fare l N,p,by unfold δ; positivity,by unfold fare fee; positivity,?_⟩
  intro r h c t n u y m
  have d₀ := (le_div_iff₀ (by positivity : 0 < K*(T+1))).mp u
  have tiny : K*(T*t) ≤ 1/4 := by
    linarith only [d₀,mul_pos k n]
  exact grid h m f z (control_paths h (slower p v h c) k (by positivity) tiny y)

def Feasible (l : ℕ+) :=
  ∃ d θ T s δ : ℝ, 0 ≤ d ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ T ∧ 0 < s ∧ 0 < δ ∧
    ∀ {r : ℝ} (h : 0 < r), r ≤ s → ∀ {t : ℝ}, 0 < t → t ≤ δ → Tests l h t d θ T

theorem from_matrices (f : Feasible l) :
    ∃ α δ C : ℝ, 0 < α ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ {r : ℝ} (h : 0 < r), r ≤ α → ∀ {t : ℝ}, 0 < t → t ≤ δ →
        ∀ k : ℤ, Grid l h t k (k.natAbs*C) := by
  obtain ⟨_,_,_,s,δ,hd,a,b,z,p,q,tst⟩ := f
  obtain ⟨u,v,C,j,i,y,go⟩ := uniform_grid l hd a b z
  refine ⟨min s u,min δ v,C,lt_min p j,lt_min q i,y,?_⟩
  intro r h c t n k
  exact go h (c.trans (min_le_right _ _)) n (k.trans (min_le_right _ _))
    (tst h (c.trans (min_le_left _ _)) n (k.trans (min_le_left _ _)))
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
