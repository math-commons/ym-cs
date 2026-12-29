import ObservedReturn

/-!
# A uniform signed comparison on an intermediate band

The depth is uniform on each bounded coupling interval for a fixed
output shape. The lower cutoff is independent of that shape.
-/

set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}



open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
variable {H₀ : ℕ}

def BandCauchy (l : ℕ+) (τ : ℝ) (k : ℤ) (a V ε L B : ℝ) :=
  ∀ M : Shape, ∃ d : ℕ, ∀ F, L ≤ F → F ≤ B → WindowSize a V F M →
    ∀ n j : ℕ, d ≤ n → d ≤ j →
      ‖observedDensity l τ k n F M - observedDensity l τ k j F M‖ ≤ ε

lemma tiny_log {x y : ℝ} (t : 5 ≤ x) (z : y ≤ exp (-(8*x))) : 3/2*y ≤ 1 := by
  rw [exp_neg,inv_eq_one_div] at z
  have e := (le_div_iff₀ (exp_pos _)).mp z
  by_cases g : 0 ≤ y
  · linarith only [e,g,mul_le_mul_of_nonneg_left
      (show 3/2 ≤ exp (8*x) by linarith only [add_one_le_exp (8*x),t]) g]
  · linarith

set_option maxHeartbeats 720000 in
theorem ReturnControl.bands
    (w : ComplexWindow p γ D σ T₀) (r : ReturnControl p γ D V d C)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (inside : Inner p m₀) (q : 0 < b) (q₁ : 16*b ≤ σ) (q₂ : 64*b ≤ d)
    (v : 0 < B) (v₁ : B ≤ V) (v₂ : 2* |C| *B ≤ b) (ha : 0 < a)
    (ht : 0 < τ) (tr : Tracing p γ D E H₀) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ H : ℝ, BandCauchy l τ k a (B*fraction a) ε L H := by
  obtain ⟨A,i,j⟩ := r _ ha
  obtain ⟨B₀,c⟩ := tr.cap (YMCS.Descent.signed_actual ht tr)
  have h := fraction_pos ha
  have u : 0 < σ := by linarith
  have cut : ∀ᶠ F : ℝ in atTop, B₀ ≤ F ∧ p.B ≤ F ∧ T₀ ≤ a*F ∧
      F ≤ exp (σ*(a*F)/2) ∧ 5 ≤ b*fraction a*F ∧
      coverCost (B*fraction a) (σ*a) F ≤ exp (-(σ*a/2*F)) ∧
      (m₀:ℝ) ≤ a*F ∧ exp (-(b*fraction a*F)) ≤ ε := by
    have y : Tendsto (fun F : ℝ => exp (-(b*fraction a*F))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (mul_pos q h)))
    filter_upwards [eventually_ge_atTop B₀,eventually_ge_atTop p.B,higher T₀ ha,
      enough_side u ha,higher 5 (mul_pos q h),smaller_exp (mul_pos u ha) (B*fraction a),
      higher m₀ ha,y.eventually (ge_mem_nhds he)] with F w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈
    exact ⟨w₁,w₂,w₃,w₄,w₅,w₆,w₇,w₈⟩
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((j.and (budget_for a ha q v₂ v i p.base)).and cut)
  filter_upwards [eventually_ge_atTop L] with L' hL' H M
  obtain ⟨d₀,d₁⟩ := c H (twiceTime M) (2*exp (-(σ*(a*H)))) (by positivity)
  refine ⟨d₀,?_⟩
  intro F f₀ f₁ m n n' t₁ t₂
  obtain ⟨⟨x,y⟩,l₁,l₀,t,e,g,r₁,a₀,e₀⟩ := hL F (hL'.trans f₀)
  have f := zero_lt_one.trans_le (p.large.trans l₀)
  have z : WindowSize a V F M := ⟨m.1,m.2.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right v.le (min_le_left _ _)).trans v₁) (by positivity))⟩
  have s : SectionOn p M := inside M (fun i => by exact_mod_cast a₀.trans (m.1 i))
  have paid := rate_saved ha q₂ q f
  have loc := rate_local ha q₁ q m f r₁
  obtain ⟨J,hj,wj⟩ := x M z n _ paid (y _ m)
  obtain ⟨J',hj',wj'⟩ := x M z n' _ paid (y _ m)
  obtain ⟨Y,Y',hy,hy',err⟩ := d₁ F l₁ f₁ n n' t₁ t₂
  have e₁ := cap_logs w t e m.1 hj hj' (twoFold M) hy hy' (fun u₀ =>
    (err u₀).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f₁ ha.le) u.le)))
        (by norm_num)))
  have g₁ := cap_distance hj hj' (hj.anchored budget) (hj'.anchored budget)
    s e₁ (tiny_log g loc)
  refine le_trans (wj.compare wj' (c := J.a 1 / J'.a 1) (g₁.trans ?_) g) e₀
  exact mul_le_mul_of_nonneg_right (by linarith only [loc]) (by
    unfold Laws.mass
    exact integral_nonneg (fun _ => norm_nonneg _))

variable {ε L : ℝ}

lemma BandCauchy.past
    (w : BandCauchy l τ k a V ε (l.val*L) (l.val*B)) :
    BandCauchy l τ k a V ε L B := by
  intro M
  obtain ⟨d,r⟩ := w (fine l M)
  refine ⟨d+1,?_⟩
  intro F h i m
  have z := r _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left i (Nat.cast_nonneg _)) (enlarge_window m l)
  rintro (_|n) (_|j) hn hj
  · omega
  · omega
  · omega
  exact (observed_contract ..).trans (z _ _ (by omega) (by omega))

lemma BandCauchy.shift (j : ℕ)
    (w : BandCauchy l τ k a V ε ((l.val:ℝ)^j*L) ((l.val:ℝ)^j*B)) :
    BandCauchy l τ k a V ε L B := by
  induction j generalizing L B with
  | zero => simpa using w
  | succ j ih =>
    rw [pow_succ,mul_assoc,mul_assoc] at w
    exact (ih w).past

def ObservedBands (l : ℕ+) (τ : ℝ) (k : ℤ) (V : ℝ) :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 0 < L → ∀ B : ℝ,
    BandCauchy l τ k a (V*fraction a) ε L B

theorem selected_bands
    (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {K' : ℝ} (ready : ReadyAlong p (p.dataAt γ D) m D' C E K')
    (inside : Inner p m₀) {P : ℝ} (tr : Tracing p γ D P H₀) :
    ∃ V, 0 < V ∧ ObservedBands l τ k V := by
  obtain ⟨σ,T,W,d,C,hσ,hW,hd,w,r⟩ := select_window hl ht budget ready
  let b := min (σ/16) (d/64)
  have z : 0 < b := by unfold b; positivity
  have t : 16*b ≤ σ := by linarith only [show b ≤ σ/16 from min_le_left _ _]
  have v : 64*b ≤ d := by linarith only [show b ≤ d/64 from min_le_right _ _]
  obtain ⟨V,f,x,y⟩ := ledger_radius hW z C
  refine ⟨V,f,?_⟩
  intro a ha ε he L hL B
  have g : Tendsto (fun j : ℕ => (l.val:ℝ)^j*L) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < l.val by
      exact_mod_cast (by omega : 1 < l.val))).atTop_mul_const hL
  obtain ⟨j,v⟩ := (g.eventually (r.bands w budget inside z t v f x y ha ht tr ε he)).exists
  exact BandCauchy.shift j (v _)

open YMCS.Descent in
theorem actual_bands (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ V : ℝ, 0 < V ∧ ObservedBands l τ k V := by
  obtain ⟨L₁,h⟩ := uniform_trial_input ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e k
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl i
  have a := (g l o (by omega) j).2
  have trial := trial_coupled_iteration (by omega) ht x sm (fun n => (a n).1) k
  obtain ⟨q,γ,A,C,μ,E,H₀,gate,w,ready⟩ := setup_trial trial
  obtain ⟨p,m,f,b,u,r₀⟩ := choose_trial_inner w gate ready
  have r := trial_equips r₀
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b
  have tr : Tracing p γ A E H₀ := ⟨u,⟨C,μ,b⟩,r₀,a⟩
  exact selected_bands hl ht b s f tr

#print axioms tiny_log
#print axioms ReturnControl.bands
#print axioms BandCauchy.past
#print axioms BandCauchy.shift
#print axioms selected_bands
#print axioms actual_bands

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
