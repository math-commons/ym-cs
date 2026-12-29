import LevelCenterVacuum
/-!
# The last retained step supplies an absolute bound for each thermal shape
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
variable {u₀ : ℝ} {b₁ : ℕ}
variable {B : Schedule} {F : Logs} {L H : ℝ}
variable {p₀ : PhaseConstants} {ρ J : ℝ} {ht : 0 < t} {Q : Shape3 → Prop}
variable {Y : Shape3 → ℕ → Record}

theorem Passage.ceiling (u : Passage P a h s δ p w r d i x y)
    (cost : p₀.Fits K₀ y.shape s y.coupling v)
    (z₀ : LocalLog p₀ K₀ P a h s δ p w r d i x y) (hs : 0 < s) :
    capMass s y ≤ vacuumSize y * exp (p₀.C * Forest.count y.shape) := by
  cases u with
  | @push M β I A G F B E W core fiber fit guard back pos =>
    obtain ⟨e⟩ := z₀ B (F:=F) core fiber fit guard back pos rfl rfl
    exact e.vacuum hs cost pos.le

theorem Recorded.ceiling {Y : Laws (site g.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R 0) (betaAt g.scheme 0) K₀ Y X)
    (cost : p₀.Funded K₀ g.scheme s σ d) (sz : faces R ≤ 648)
    (ph : LocalLogs p₀ K₀ P a h s δ p w r d n X) (hs : 0 < s) (hn : 0 < n) :
    capMass s (X n) ≤ vacuumSize (X n) * exp (p₀.C * (216*(g.scheme.H:ℝ)^3)) := by
  cases n with
  | zero => omega
  | succ i =>
    have a₀ := cost R sz 0
    have b₂ : p₀.Fits K₀ (X (i+1)).shape s (X (i+1)).coupling (σ * betaAt g.scheme 0 /
        (g.scheme.ell:ℝ)^d / 2) := by rw [f.2.1]; exact a₀
    have l₀ : Forest.count (X (i+1)).shape ≤ 216*(g.scheme.H:ℝ)^3 := by
      rw [f.2.1]
      simpa using site_volume g.scheme R 0 sz
    refine ((f.2.2 i (Nat.lt_succ_self i)).ceiling b₂ (ph i (Nat.lt_succ_self i)) hs).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left l₀ p₀.error)) (norm_nonneg _)

#print axioms Passage.ceiling
#print axioms Recorded.ceiling

end YMCS.Level.PureGuard
