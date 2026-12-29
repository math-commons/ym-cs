import ConditionedPart
import PairedSupply
import HistoryFactor

/-! A single incoming interaction on a fixed Wilson step. The bounded
logarithm of the full conditioned integral must represent the very same
addition as the stored rows, also at trial inputs. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Prediction Germ Stationary ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.HighForm.Series YMCS.ImplicitRows Conversion
open YMCS.AnalyticHistory YMCS.Vertices YMCS.MeanSeries MeasureTheory
open TwoFields.Coarse (highPrice trimRows)
namespace Combined

variable {l : ℕ+} {M : Shape} {β τ t m H R K C₁ T₀ L₀ : ℝ}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {B : Branch l M β τ A} {s₁ s₂ : Scale l m H} {k j : ℤ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M} {V : SeriesMat l M}
  {L : JointLift l M} {G₁ G₂ G₀ : JointSource l M} {T : Parameters}

/-- The complete mask has a nonvanishing exponential with a uniformly
priced invariant centered part. The scalar in the first identity belongs
to the same update as the integral in the second. -/
theorem trial_high_mix [LinearOrder (Free l M)]
    (p₀ : 0 < t) (ht : 0 < τ) (old : Solved τ (fine l M) β C A)
    (o₁ : TestedRows s₁ B S V t (scaleHigh s₂) k R K G₁ L)
    (o₂ : TestedRows s₁ B S V t (scaleHigh s₂) j R K G₂ L)
    (o₀ : TestedRows s₁ B S V t (scaleHigh s₂) 0 R K G₀ L)
    (lifted : LiftGerm B t (scaleHigh s₂) V L)
    (hl : 2 ≤ l.val) (eq : s₂.r = s₁.r) (p : 0 ≤ T₀)
    (le : fixed s₁ k j R K ≤ C₁)
    (ready : TwoFields.Coarse.Ready s₂ (C₁+T₀) T)
    {det : YMCS.AnalyticHistory.Family M}
    (cost : YMCS.AnalyticHistory.fits s₂.disk.data.pos det L₀)
    (cov : ∃ D, Invariant D (t/2) det)
    {x : YMCS.AnalyticHistory.Family (fine l M)} {D : Domain (fine l M)}
    (fit : YMCS.AnalyticHistory.fits s₂.disk.data.pos x T₀)
    (inv : Invariant D (t/2) x) :
    let G := joined G₁ G₂ G₀ + TwoFields.inserted x L
    let f := additionAt volume det G ready
    ∃ Y, YMCS.AnalyticHistory.fits s₂.disk.data.pos Y (highPrice l T.u * T.t^2) ∧
      (∃ E, Invariant E (t/2) (trimRows Y)) ∧
      ∀ u, ∀ hu : Propagation.Box u,
        f.removed + sumAt f.rows u = sumAt det u + sumAt Y u ∧
        Complex.exp (sumAt Y u) = mixIntegral s₂ T G u hu := by
  intro G f
  have r := joint_cost eq o₁ o₂ o₀ p fit
  have a : TwoFields.Anchors s₂ (TwoFields.corners l M) (C₁+T₀) G :=
    ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
  obtain ⟨Y,b,e,y⟩ :=
    high_part p₀ ht old o₁ o₂ o₀ lifted hl eq p le ready det x fit D inv
  obtain ⟨_,_,acc,_⟩ :=
    joint_supply p₀ ht old o₁ o₂ o₀ lifted hl eq p le ready cost cov x fit D inv
  refine ⟨Y,b,e,fun u hu => ⟨y u hu,?_⟩⟩
  have h : Complex.exp (f.removed + YMCS.AnalyticHistory.total f.rows (unitPoint u hu)) =
      (additionAt volume det G ready).factor (unitPoint u hu) :=
    acc.proof.2 _
  have z : f.removed + sumAt f.rows u = sumAt det u + sumAt Y u := y u hu
  rw [unit_total f.rows hu,z,Complex.exp_add,history_factor a ready det hu,
    mix_eq a ready hu] at h
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) h

/-- Germ of the very same source used for the complete mask. The old
interaction is read as a difference of two totals in the raw gauge. -/
theorem trial_high_germ
    (o₁ : TestedRows s₁ B S V t (scaleHigh s₂) k R K G₁ L)
    (o₂ : TestedRows s₁ B S V t (scaleHigh s₂) j R K G₂ L)
    (o₀ : TestedRows s₁ B S V t (scaleHigh s₂) 0 R K G₀ L)
    (lifted : LiftGerm B t (scaleHigh s₂) V L)
    (eq : s₂.r = s₁.r) (p : 0 ≤ T₀)
    {v : YMCS.AnalyticHistory.Family (fine l M)} {D : Domain (fine l M)}
    (fit : YMCS.AnalyticHistory.fits s₂.disk.data.pos v T₀)
    (inv : Invariant D (t/2) v) (b : ℝ) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
      ∃ W : Form (leftAction B (atField t (enter t u))),
        ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
          let O := HighForm.root W.symm
          let a := atField t (enter t u)
          let Φ := fun i => physicalFactor (leftAction B a) i (B.center (lift a))
            b (scaleHigh s₂) O x
          let y := fun z => angleAt B t (enter t u) (injection O (scaleHigh s₂) z)
          response (joined G₁ G₂ G₀ + TwoFields.inserted v L) b u x =
            Φ k * Φ j / Φ 0 * Complex.exp (sumAt v (y x) - sumAt v (y 0)) := by
  have a₁ := o₁.budget eq
  have a₂ := TwoFields.add_sources _ _ a₁
    (TwoFields.inserted_bounds _ _ v L fit p (o₁.shifted eq))
  filter_upwards [o₁.feed v D lifted inv,o₁.reads,o₂.reads,o₀.reads,Propagation.boxes]
    with u g r₁ r₂ r₀ hu
  obtain ⟨hw,W,w,h⟩ := g hu
  obtain ⟨_,W₁,w₁,h₁⟩ := r₁ hu
  obtain ⟨_,W₂,w₂,h₂⟩ := r₂ hu
  obtain ⟨_,W₀,w₀,h₀⟩ := r₀ hu
  have e₁ := mat_faithful (w₁.symm.trans w)
  have e₂ := mat_faithful (w₂.symm.trans w)
  have e₀ := mat_faithful (w₀.symm.trans w)
  have hz : Propagation.Box (0 : Slot l M → ℝ) := by intro i; simp
  have c := h.self_of_nhds hz b
  have d := h₁.self_of_nhds hz b
  dsimp only at c d
  rw [e₁,← response_eq hu hz,response_rest a₁ hu] at d
  rw [Complex.exp_add,← response_eq hu hz,response_rest a₂ hu,← d,mul_one,one_mul] at c
  refine ⟨W,?_⟩
  filter_upwards [h,h₂,h₀,Propagation.boxes] with x f f₂ f₀ hx
  have r := f hx b
  have s := f₂ hx b
  have z := f₀ hx b
  dsimp only at r s z ⊢
  rw [Complex.exp_add,← response_eq hu hx,c] at r
  rw [e₂,← response_eq hu hx] at s
  rw [e₀,← response_eq hu hx] at z
  have jn : joined G₁ G₂ G₀ + TwoFields.inserted v L =
      joined (G₁ + TwoFields.inserted v L) G₂ G₀ := by unfold joined; abel
  rw [jn,response_exp b hu hx,s,z,Complex.exp_sub]
  rw [mul_comm] at r
  have value := (eq_div_iff (Complex.exp_ne_zero _)).mpr r
  rw [value]
  ring

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
