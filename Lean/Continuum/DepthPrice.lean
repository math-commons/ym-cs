import DepthAnchor

/-! Quantitative separation of the classical and signed costs in D1.
The comparison uses only the real cap, at the actual chart scale. -/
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

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}

def oscillation (p : Setup l τ k) (Y : OutputSeries M) (u : AngleBox M p.c) :=
  Scalar.value Y u.val - Scalar.value Y 0

def potential (p : Setup l τ k) (F : ℝ) (Y : OutputSeries M) (u : AngleBox M p.c) : ℂ :=
  -(((Scalar.value Y (enter p.t u.val)-Scalar.value Y 0).re * p.t^2 * F : ℝ) : ℂ)

lemma split_cost (p : Setup l τ k) (F : ℝ) (X : CoreRows M) (u : AngleBox M p.c) :
    centered p F X u = potential p F X.classical u + oscillation p X.quantum u :=
  centered_price X p.t F u.val

lemma potential_cost {δ : ℝ} (gate : Gate p.t) (b : 0 ≤ F) (c : F ≤ B)
    (bound : ∀ v, ‖v‖ ≤ p.c → ‖Scalar.value X'.classical v - Scalar.value X.classical v‖ ≤ δ)
    (u : AngleBox M p.c) :
    ‖potential p F X'.classical u - potential p F X.classical u‖ ≤ (δ + δ)*p.t^2*B := by
  have m := bound _ ((gate.inside (u.property.trans (smaller p).le)).trans u.property)
  have y := bound 0 (by rw [norm_zero]; exact p.room.live.le)
  rw [potential,potential,neg_sub_neg,norm_sub_rev,← Complex.ofReal_sub,← sub_mul,← sub_mul,
    ← Complex.sub_re,Complex.norm_real,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg b,Real.norm_eq_abs,sub_sub_sub_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    ((norm_sub_le ..).trans (add_le_add m y))) (sq_nonneg _)) c b
    (mul_nonneg (add_nonneg ((norm_nonneg _).trans y) ((norm_nonneg _).trans y)) (sq_nonneg _))

theorem classical_paid (gate : Gate p.t) (cube : ClassicalCube l τ p.t P M)
    (γ D B : ℝ) (H₀ : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, ∀ F, p.B ≤ F → F ≤ B → ∀ n n' : ℕ, d ≤ n → d ≤ n' →
      ∀ {J J' X X'}, Produced p γ D P H₀ n M F J X → Produced p γ D P H₀ n' M F J' X' →
      ∀ u, ‖potential p F X'.classical u - potential p F X.classical u‖ ≤ ε := by
  obtain ⟨f,q⟩ := cube
  have e : Tendsto (fun x : ℝ => ((x+x)+(x+x))*p.t^2*B) (𝓝[>] 0) (𝓝 0) := by
    have s := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (a := (0:ℝ)) tendsto_id
    simpa using (((s.add s).add (s.add s)).mul_const (p.t^2)).mul_const B
  obtain ⟨δ,δp,i⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (e.eventually (ge_mem_nhds he))).exists
  obtain ⟨d,t⟩ := q p.c p.room.live.le (smaller p) δ δp
  have h {n F J X} (u : Produced p γ D P H₀ n M F J X) (hn : d ≤ n)
      (v) (a : ‖v‖ ≤ p.c) : dist (f v) (Scalar.value X.classical v) < δ := by
    obtain ⟨x,G,rfl,_,rep,k,e⟩ := u.action
    rw [e,← sum_total _ (unit_box (a.trans (smaller p).le))]
    exact t x hn G rep k v a
  refine ⟨d,?_⟩
  intro F j b n n' a c J J' X X' u u' w
  refine (potential_cost (δ := δ+δ) gate (zero_le_one.trans (p.large.trans j)) b ?_ w).trans i
  intro v hv
  rw [← dist_eq_norm]
  exact (dist_triangle_left _ _ (f v)).trans
    (add_le_add (h u' c v hv).le (h u a v hv).le)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
