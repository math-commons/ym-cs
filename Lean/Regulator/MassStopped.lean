import MassPrice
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

def source (l : ℕ+) (k : ℤ) (M : Shape) (F : ℝ) (n : ℕ) :=
  Laws.start (inputGrid l n M) (F*l.val^n) k

def tiltPrice (p : Setup l τ k) (D : ℝ) (M : Shape) (F : ℝ) :=
  p.base + p.slope D * (count M/F^3) * F

/-- Both numbers come from one actual schedule. In particular u.offset
records the difference of the real log densities at the identity. -/
def Stopped (p : Setup l τ k) (M : Shape) (F : ℝ) (n : ℕ) (x y : ℝ) :=
  ∃ (z : ℕ → Level) (u : Ledger z) (I J : Laws (z n).grid) (T : Profile (z n).grid)
    (plan : Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k n (z n) I J T),
    (z n).grid = M ∧ (z n).coupling = F ∧
    (z 0).grid = inputGrid l n M ∧ (z 0).coupling = F*l.val^n ∧
    (∀ i ≤ n, (z i).coupling = F*l.val^(n-i)) ∧ Sharp l u p.C₂ p.C₃ n ∧
    Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) plan ∧
    OnLedger (z n) u k n I J ∧ x = u.offset n ∧ y = J.mass

def Quoted (p : Setup l τ k) (D : ℝ) (M : Shape) (F : ℝ) (n : ℕ) (x y : ℝ) :=
  Stopped p M F n x y ∧
    y/(exp x*(source l k M F n).reference) ≤ exp (tiltPrice p D M F)

/-- A scalar sequence carried by a recorded schedule. Keeping the
balance equation here lets us identify each earlier scalar with the
density at the identity on the corresponding physical prefix. -/
def PathLog (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (M : Shape) (B : ℝ) (n : ℕ) (x : ℕ → ℝ) :=
  ∃ (z : ℕ → Level) (u : Ledger z) (I J : Laws (z n).grid) (T : Profile (z n).grid),
    (z n).grid = M ∧ (z n).coupling = B ∧ x = u.offset ∧
    Q n z ∧ u.Balanced p.s₂ p.t p.L p.T n ∧
    Nonempty (Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k n (z n) I J T)

variable {Q : ℕ → (ℕ → Level) → Prop}

theorem stop_along (run₀ : Along p Q) (price : Forest.Prices p.c₀ D) (f : p.B ≤ F)
    (s : p.response/(p.t₀*F^2) ≤ 1/2) (t : Tall p.m M)
    (w : Periods p.C₃ p.r p.t p.s₂.r (1/8) M) (n : ℕ) :
    ∃ x y, PathLog p Q M F n x ∧ Quoted p D M F n (x n) y := by
  obtain ⟨z,W,m,e,b,run,zq,get⟩ := run₀ n M F f
  obtain ⟨u,_,bal,_,sharp,_,seen⟩ := run
  obtain ⟨I,J,T,plan,loc,en,last,live,_⟩ := seen n le_rfl
  have i : (z 0).grid = inputGrid l n M := by rw [plan.source_grid,m]
  have j : (z 0).coupling = F*l.val^n := by simpa using b 0 (Nat.zero_le _)
  refine ⟨u.offset,J.mass,⟨z,u,I,J,T,m,e,rfl,zq,bal,⟨plan⟩⟩,
    ⟨z,u,I,J,T,plan,m,e,i,j,b,sharp,en,live,rfl,rfl⟩,?_⟩
  obtain ⟨_,ball⟩ := get (by rwa [m]) u I J T plan bal loc
  have q := p.large.trans f
  have g := zero_lt_one.trans_le q
  obtain ⟨B,ad,v,c,a⟩ := available price q s
    (div_nonneg (Forest.count_pos M).le (pow_nonneg g.le 3))
  have vs : B.v = boxSize (z n) := by
    change B.v = Forest.count (z n).grid / (z n).coupling^3
    rw [m,e,v]
  have h := variation plan ad (by rwa [m]) e.ge vs last (by
    intro r
    have u₁ := plan.ball_pair (ball _ le_rfl) r
    exact (u₁.moments price (by rw [e]; exact q) live.1.run
      (Laws.initial _ _ _) (Laws.actual_positive _ _ _)).mixture)
  rw [Laws.scale,live.2,i,j,c,a,v,e] at h
  exact h

theorem stop_at (price : Forest.Prices p.c₀ D) (f : p.B ≤ F)
    (s : p.response/(p.t₀*F^2) ≤ 1/2) (t : Tall p.m M)
    (w : Periods p.C₃ p.r p.t p.s₂.r (1/8) M) (n : ℕ) :
    ∃ x y, Quoted p D M F n x y := by
  have w₀ : Along p (fun _ _ => True) := by
    intro i N B b
    obtain ⟨z,W,h,e,q,r,t⟩ := p.run i N B b
    exact ⟨z,W,h,e,q,r,trivial,t⟩
  obtain ⟨x,y,_,q⟩ := stop_along w₀ price f s t w n
  exact ⟨x n,y,q⟩

/-- One threshold for the entire physical range, independent of depth. -/
theorem uniform_stop (price : Forest.Prices p.c₀ D) (ha : 0 < a) (hv : 0 < V) :
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M → ∀ n, ∃ x y, Quoted p D M F n x y := by
  filter_upwards [window_room p ha hv,small_tilt p,eventually_ge_atTop p.B] with F w u f M s n
  exact stop_at price f u.2 (w M s).1 (w M s).2 n

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
