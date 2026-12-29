import ForwardMove
set_option autoImplicit false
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)


open Forest (Captures physical_enter Chord SmallFrames)
variable {E' : Branch l M β τ P} {s₀ a w D₄ L₃ : ℝ}

variable {a₀ : ℝ} {ha : 0 < a₀} {d₃ d₄ : ℝ} {n₀ : ℕ}
variable {G : Dens (fine l M)} {F : Dens M} {n : ℕ}

/-- The constants precede the length, the action history, the
spacing and the particular choice of a stored physical window. -/
def CommonEntry (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a₀)
    (D K R D₀ δ₀ J₀ ρ t b d₃ : ℝ) (n₀ : ℕ) (d₄ : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
    {G : Dens (fine l M)} {F : Dens M} {n : ℕ}
    {B : Branch l M β τ A} {E : Branch l M β τ (candidate n t β A G)}
    {W : Comparison.Window l M} {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {ε δ : ℝ},
    Route l τ h ha D K R D₀ δ₀ J₀ ρ t n (fine l M) β C A G →
    Route l τ h ha D K R D₀ δ₀ J₀ ρ t (n+1) M (β/l.val)
      (Schur.step l M τ C) B.output F →
    0 < ε → d₃ ≤ δ → Forest.Tall n₀ M → Move s₁ s₂ R K t b ε δ B E W →
    Forest.Forward W.cut d₄ d₄

lemma entry_cost (L D : ℝ) (p : 0 < L) (y : 0 < d₃) :
    ∃ a, 0 < a ∧ D * (L*a) ≤ d₃ := by
  let x := (|D|+1)*L
  have e : 0 < x := by unfold x; positivity
  have f : D*L ≤ x := mul_le_mul_of_nonneg_right
    ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)) p.le
  refine ⟨d₃/x,by positivity,?_⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ d₃/x)).trans_eq
    (mul_div_cancel₀ _ e.ne')

theorem common_entry (h : 0 < r) (ha : 0 < a₀) (D J₀ : ℝ)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (tune : Tuned R D₀ K ρ δ₀)
    (gate : Gate t) (v : 0 < b) (y₀ : 0 < d₃) :
    ∃ n₀ d₄, 0 < d₄ ∧ CommonEntry l τ h ha D K R D₀ δ₀ J₀ ρ t b d₃ n₀ d₄ := by
  obtain ⟨s,L₀,u,m,H,W,q,c⟩ := common_core h ha D J₀ hl ht tune gate.pos
  have rate : 0 < s/4 := div_pos c.rate (by norm_num)
  obtain ⟨α,L,hα,hL,root⟩ := choose_root l c.lower c.upper rate (abs_nonneg W)
  obtain ⟨a,w,pay⟩ := entry_cost L W hL y₀
  obtain ⟨q₁,v₁,log⟩ := Forest.chord_exists w
  obtain ⟨s₀,k,small⟩ := proxy_size hl ht c.rate c.cost c.width c.pos (half_pos v₁)
  obtain ⟨d,pos,cap⟩ := covers c.pos gate
  obtain ⟨s₁,i,ins⟩ := inscribe gate.pos (lt_min v (half_pos pos))
  obtain ⟨n₀,d₄,nd,entry⟩ := Forest.capture_threshold l (lt_min k i) v₁
  refine ⟨n₀,d₄,nd,?_⟩
  intro M β C A G F n B E W₀ m₁ H₁ z₁ z₂ ε δ prev post e d₀ height move
  obtain ⟨E₁,o⟩ := fixed_center (B := B) c prev post
  apply entry height
  apply move.capture o ⟨pos,cap⟩ _ _ (root (positive_moment o.kinetic)) rate.le hα.le
    log e hL.le w.le (pay.trans d₀)
  · intro V k₀
    obtain ⟨u,g,x⟩ := ins (small_mono k₀ (min_le_right _ _))
    exact ⟨u,g.trans (min_le_left _ _),
      (g.trans (min_le_right _ _)).trans_lt (half_lt_self pos),x⟩
  · exact fun V j => small prev.ends.1 (c.disk prev) o V (small_mono j (min_le_left _ _))

end
end YMCS.Torus.Vacuum.Slice.Continuation
