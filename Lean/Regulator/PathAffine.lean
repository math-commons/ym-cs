import PathShift
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
variable {X Y : Mat l M} {N j : ℕ} {T : ℝ}

def line (X Y : Mat l M) (u : ℝ) := X + u • Y

def Ready (h : 0 < r) (t K T : ℝ) (X Y : Mat l M) :=
  Rows (geo l M h) Y T ∧ ∃ D, ∀ u ∈ Set.Icc (0:ℝ) 1,
    price h (line X Y u) K ∧ frames D t (line X Y u)

def Mesh (K T : ℝ) (N : ℕ) := 0 < N ∧ 4*K*T ≤ (N : ℝ)

lemma mesh_exists (K T : ℝ) : ∃ N, Mesh K T N := by
  obtain ⟨N,a⟩ := exists_nat_gt (max 0 (4*K*T))
  exact ⟨N,by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) a),
    (lt_of_le_of_lt (le_max_right _ _) a).le⟩

lemma segment (y : Rows (geo l M h) Y T) (p : 0 < N) (j : ℕ) :
    Rows (geo l M h)
      (line X Y (j/(N:ℝ)) - line X Y ((j+1:ℕ)/(N:ℝ))) ((1/(N:ℝ))*T) := by
  rw [line,line,add_sub_add_left_eq_sub,← sub_smul,Nat.cast_succ,
    show (j:ℝ)/N - (j+1)/N = -(1/(N:ℝ)) by ring]
  simpa only [abs_neg,abs_of_nonneg (show 0 ≤ 1/(N:ℝ) by positivity)] using
    KernelRows.scale y (-(1/(N:ℝ)))

lemma fraction (q : 0 < N) (a : j ≤ N) :
    (j:ℝ)/N ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast a)⟩

lemma budget (a : Mesh K T N) : K*(1/(N:ℝ)*T) ≤ 1/4 := by
  have p : 0 < (N:ℝ) := by exact_mod_cast a.1
  rw [show K*(1/(N:ℝ)*T) = (4*K*T)/(4*N) by field_simp,div_le_div_iff₀
    (by positivity) (by norm_num)]
  linarith [a.2]
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
