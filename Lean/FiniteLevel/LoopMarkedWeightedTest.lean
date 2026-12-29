import LoopMarkedWeightedRow

/-!
# Extending the displacements to a variable absolute-series radius at fixed clipping
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable {ρ : ℝ} (r₀ : 0 < ρ)
    (u₀ : UnitRows (TwoFields.corners l M) hσ
      (locate ∘ AnalyticHistory.tail) (rawRow W ρ))


variable {d : ℕ}

variable (read : FieldSeries (rawRadius s ρ) 1 ψ F)
include mv W in
theorem raw_at (X : Modes l M)
    (p : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1) :
    rowAt (rawRow W ρ) (highArgument (scaleHigh s) ε X) 0 = rc (rawPoint W s ρ ε X) := by
  let v := highArgument (scaleHigh s) ε X
  have h : disk (TwoFields.combined v (0:AngleSlot M → ℂ)) := by
    rintro (a|a)
    · simpa [TwoFields.combined] using p a
    simp [TwoFields.combined]
  funext i
  rw [rowAt,rawRow,ev_eq _ h,map_sum,rc,rawPoint,draw_of_natural _ (edge_jet mv W i.1).turns]
  have a : draw (scalar (rows (edgeRow W i.1))) univ X i.2 =
      ∑ j, scalar (rows (edgeRow W i.1)) j * X j i.2 := by simp [draw]
  rw [a,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [MeanSeries.letter]
  change test (Occurrence.character _ h) (atom _ _) = _
  rw [basis_eval,Occurrence.point]
  simp [v,TwoFields.combined,highArgument]
  ring

include mv W src r₀ u₀ read

lemma row_value_at (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ev (rowAt (rawRow W ρ) (highArgument (scaleHigh s) ε X) 0) F =
      ψ (displaced W ε X) := by
  have ht := high_unit src X hX
  have h := disk_row _ _ _ _ u₀ _ 0 ht (by intro; simp)
  rw [raw_at mv W (ρ:=ρ) X ht] at h ⊢
  have u : ∀ i, |rawPoint W s ρ ε X i| ≤ 1 := by
    intro i
    simpa [rc] using h i
  have v : ‖rawPoint W s ρ ε X‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simpa using u i)
  rw [← raw_exp W s r₀ X,← read _ v u]
  rfl

theorem row_split_at (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    BoundMarks.value s ε X 0 (subst F (rawRow W ρ)) = ψ (displaced W ε X) - ψ 1 := by
  obtain ⟨a,d,_⟩ := physical_disc src
  have z : (0 : Modes l M) ∈ Gibbs.box (Free l M) (δ/ε) := by
    rw [box_balls]
    intro i
    simpa using (div_pos d a).le
  have f := row_value_at mv W src hσ r₀ u₀ read 0 z
  have u : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by ext; simp [highArgument]
  have y : displaced W ε 0 = 1 := by
    funext i
    rw [link_value,map_zero,smul_zero,Colour.move_zero]
    rfl
  rw [u,y] at f
  rw [increment_actual _ _ _ _ _ src u₀ X hX 0 (by intro; simp),
    increment,row_value_at mv W src hσ r₀ u₀ read X hX,f]

theorem row_test_at (odd : Odd (d+1))
    (base : ψ 1 = 0)
    (bounded : ∀ Y, ‖ψ Y‖ ≤ 2) (cont : Continuous ψ)
    (limit : ∀ X : Modes l M, Tendsto (fun z : ℝ =>
      ψ (displaced W ε (z • X)) / (z:ℂ)^d) (𝓝[≠] 0) (𝓝 (J X))) :
    InitialTest s ε δ (subst F (rawRow W ρ)) (fun X => ψ (displaced W ε X)) J d := by
  have h (Y : Modes l M) (hY : Y ∈ Gibbs.box (Free l M) (δ/ε)) :
      BoundMarks.value s ε Y 0 (subst F (rawRow W ρ)) = ψ (displaced W ε Y) := by
    rw [row_split_at mv W src hσ r₀ u₀ read Y hY,base,sub_zero]
  have a (X : Modes l M) (hx : X ∈ Gibbs.box (Free l M) (δ/ε)) :
      (∀ j < d, piece s ε 0 (subst F (rawRow W ρ)) j X = 0) ∧ piece s ε 0 (subst F (rawRow W ρ)) d X = J X := by
    apply Ray.through s ε 0 _ X (by intro i; simp) (high_unit src X hx)
    refine (limit X).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz
    rw [h _ (Ray.ball_scale X hx (by simpa using hz))]
  refine ⟨odd,fun X hx => (a X hx).1,fun X => bounded _,cont.comp ?_,
    fun X hx => ⟨h X hx,(a X hx).2⟩⟩
  · apply continuous_pi
    intro e
    simp_rw [link_value]
    exact Angular.cont_move.comp ((edgeRow W e).continuous_of_finiteDimensional.const_smul ε)

#print axioms raw_at
#print axioms row_value_at
#print axioms row_split_at
#print axioms row_test_at
end YMCS.Torus.WilsonLoop.Marked.Ball
