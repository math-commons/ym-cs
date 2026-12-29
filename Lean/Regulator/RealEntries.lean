import RealInterpolation
/-! Cauchy's estimate can be replaced by purely real tests.
No common complex domain for a stationary point is assumed. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}

variable {L : ℝ}

def RealTest (l : ℕ+) (τ : ℝ) (p : ℕ) :=
  ∃ R δ K L : ℝ, 0 < R ∧ 0 < δ ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
    Solved τ M (β/l.val) (Schur.step l M τ C) B.output →
    ∀ (e c : AngleSlot M) (b : ListOf M p), ∃ f : (Fin p → ℝ) → ℝ,
      f =ᶠ[𝓝 0] entry B e c ∘ spreadMap b univ ∧
      ThreeBounds f (2*R) (K * Real.exp (-δ * span c e)) L

lemma eval_one (f : (Fin 1 → ℝ) → ℝ) :
    |iteratedFDeriv ℝ 1 f 0 pulse| ≤ ‖fderiv ℝ f 0‖ := by
  rw [← Real.norm_eq_abs,iteratedFDeriv_succ_apply_right]
  change ‖fderiv ℝ f 0 (pulse 0)‖ ≤ _
  simpa only [pulse,Pi.norm_single,norm_one,mul_one] using! (fderiv ℝ f 0).le_opNorm (pulse 0)

lemma eval_two (f : (Fin 2 → ℝ) → ℝ) :
    |iteratedFDeriv ℝ 2 f 0 pulse| ≤ ‖fderiv ℝ (fderiv ℝ f) 0‖ := by
  rw [← Real.norm_eq_abs,iteratedFDeriv_succ_apply_right,iteratedFDeriv_succ_apply_right]
  let T := fderiv ℝ (fderiv ℝ f) 0
  change ‖T (pulse 0) (pulse 1)‖ ≤ _
  have b : ‖T (pulse 0)‖ ≤ ‖T‖ := by simpa only [pulse,Pi.norm_single,norm_one,mul_one] using! T.le_opNorm (pulse 0)
  simpa only [pulse,Pi.norm_single,norm_one,mul_one] using! ((T (pulse 0)).le_opNorm (pulse 1)).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))

theorem real_across (hl : 2 ≤ l.val) (ht : 0 < τ) (h : RealTest l τ p)
    (u : ∀ R δ K L : ℝ, 0 < R → 0 < δ → 0 ≤ K → 0 ≤ L →
      ∃ d T : ℝ, 0 < d ∧ 0 ≤ T ∧ ∀ n : ℕ, ∀ f : (Fin p → ℝ) → ℝ,
      ThreeBounds f (2*R) (K * Real.exp (-δ * n)) L →
      |iteratedFDeriv ℝ p f 0 pulse| ≤ T * Real.exp (-d * n)) :
    Across l τ (p+2) := by
  obtain ⟨R,δ,K,L,hr,hd,hk,hL,a⟩ := h
  obtain ⟨d,T,pd,pt,r⟩ := u R δ K L hr hd hk hL
  obtain ⟨d₀,pd₀,f⟩ := per_depth hl ht
  obtain ⟨y,W,hy,hW,g⟩ := f 0
  let Z := W * (2 / ((y/(((p+2:ℕ):ℝ)+1))/(((p+2:ℕ):ℝ)+1)))^(p+2)
  refine ⟨min d₀ d,max Z T,lt_min pd₀ pd,pt.trans (le_max_right _ _),?_⟩
  intro m M β C F s
  cases m with
  | zero =>
    have w := decay (by omega : 2 ≤ p+2) (Inputs.solved s) (by positivity) (g s (p+2))
    exact weaker (by unfold Z; positivity : 0 ≤ Z) (le_max_left _ _) (min_le_left _ _) w
  | succ m =>
    cases s with
    | step s B ok =>
      have hb := (Schur.history (tower_properties (data (Inputs.solved s)).2.1).1).1
      refine weaker pt (le_max_right _ _) (min_le_right _ _) ?_
      intro b
      obtain ⟨i,j,ne,dist⟩ := farthest (by omega) b
      obtain ⟨σ,hj,hi⟩ := order_pair i j ne
      have perm := (analytic ok).iteratedFDeriv_comp_perm (fun i => unit (b i)) σ
      let t := fun a : Fin p => b (σ a.castSucc.castSucc)
      obtain ⟨H,q,v⟩ := a s B ok (b j) (b i) t
      have eq := (q.iteratedFDeriv ℝ p).self_of_nhds
      have w := r _ H v
      rw [eq,show span (b i) (b j) = diameter b from dist] at w
      rw [derivative,← perm]
      have lemma₁ := pair_exact B hb ok (b ∘ σ)
      simp only [derivative,Function.comp_apply,hj,hi] at lemma₁
      exact (congrArg (fun x : ℝ => |x|) lemma₁).le.trans w

theorem real_jets (hl : 2 ≤ l.val) (ht : 0 < τ)
    (a : RealTest l τ 1) (b : RealTest l τ 2) : Uniform l τ 3 ∧ Uniform l τ 4 := by
  constructor
  · apply cubic
    refine real_across hl ht a ?_
    intro R δ K L hr hd hk hL
    exact ⟨2*δ/3,slopeCost R K L,by positivity,by unfold slopeCost; positivity,
      fun n f s => (eval_one f).trans (interpolated n hr hd hk hL s).1⟩
  · apply quartic
    refine real_across hl ht b ?_
    intro R δ K L hr hd hk hL
    exact ⟨δ/3,bendCost R K L,by positivity,by unfold bendCost; positivity,
      fun n f s => (eval_two f).trans (interpolated n hr hd hk hL s).2⟩

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
