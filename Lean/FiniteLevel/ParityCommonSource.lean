import ParityPoleMoving

/-!
# Common sources on recorded moves

The first task in PARITY-MASTER-PLAN is to retain a single source at
every signed integration, including those with inherited interactions.
The packet calculation below follows ActualSource.keep_source. Retaining
a predicate of the selected source allows the frame identities to be
proved for that very source before introducing the existential.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}

open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)

open YMCS.Occurrence YMCS.OutputRow TwoFields.Coarse Comparison.Window
variable
  (j : GoodKernel l q₀) (c₀ : Covers t q₀ d₀)
  (a : Preserves Y V L t (scaleHigh s₂))
  (adm : Slice.Admitted J) (input₀ : PatchLive J t d₀)
  (inc : Unnormalized J Y V G t (scaleHigh s₂) τ T.t)
  (cap : T.δ < d₀ * scaleHigh s₂)
  (bound : TwoFields.Anchors s₂ (TwoFields.corners l M) ξ G)
  (ready : TwoFields.Coarse.Ready s₂ ξ T)
open TwoFields YMCS.SignedCover.TiltDisk

def ExactSourceWith (P₀ : JointSource l M → Prop) (s : Scale l m₁ H₁) (E : Branch l M β τ P) (t b ε δ : ℝ)
    (J : Field (fine l M) → ℂ) : Prop :=
  ∃ (T : Parameters) (ξ : ℝ) (G : JointSource l M),
    T.t = ε ∧ T.δ = δ ∧ TwoFields.Coarse.Ready s ξ T ∧
    TwoFields.Anchors s (corners l M) ξ G ∧
    P₀ G ∧
    ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ b → ∃ h : ∀ i, |u i| ≤ 1,
    ∀ W : CoreForm E t u, signedPacket W J T.t (T.δ/T.t) 0 ≠ 0 ∧
    ∀ X ∈ Gibbs.box (Free l M) (T.δ/T.t), signedPacket W J T.t (T.δ/T.t) X =
      signedPacket W J T.t (T.δ/T.t) 0 * Complex.exp
        (∑' a, factors s (corners l M) (Conversion.coord (unitPoint u h)) a *
          (input s (corners l M) G).term T X a)

include gate cover core rep pr spec pos j c₀ a adm input₀ inc cap bound ready in
private theorem keep_with {P₀ : JointSource l M → Prop} (extra : P₀ G) {b : ℝ} (p₁ : b < d) (p₂ : b < d₀) :
    ExactSourceWith P₀ s₂ E t b T.t T.δ J := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  refine ⟨T,ξ,G,rfl,rfl,ready,bound,extra,?_⟩
  intro u hu'
  have hu : ‖u‖ < d := hu'.trans_lt p₁
  have h₀ : ‖u‖ < d₀ := hu'.trans_lt p₂
  have wz : ‖(0 : Slot l M → ℝ)‖ < d₀ := by simpa using c₀.1
  have nz : J (E.center (expPoint t u)) ≠ 0 := by
    obtain ⟨y,g,e⟩ := a u 0 (h₀.trans c₀.2.1) (wz.trans c₀.2.1)
    rw [center_readback gate cover core hu rep,← at_rest Y V t (scaleHigh s₂),← adm.inv g,← e]
    exact input₀.2 _ (y.trans_lt (max_lt h₀ wz))
  have h := unit_box (hu.trans cover.2.1).le
  refine ⟨h,?_⟩
  intro W
  let D' := factors s₂ (corners l M) (Conversion.coord (unitPoint u h))
  let z := profile (input s₂ (corners l M) G) T D'
  let C := (common volume W T.t (T.δ/T.t) : ℂ) * J (E.center (expPoint t u))
  have f (X : Modes l M) (hx : X ∈ Gibbs.box (Free l M) (T.δ/T.t)) :
      signedPacket W J T.t (T.δ/T.t) X = C * Complex.exp (z X) := by
    have y := (box_balls X).mp hx
    have g := atSource_small s₂ T X y ready.toTuning
    unfold signedPacket C z D'
    rw [ratio_factor gate cover core rep pr spec pos j c₀ a adm input₀.1 inc cap hu h₀ W y,
      profile_value hx,full_exponent s₂ _ G bound ready.toTuning
        (Conversion.coord (unitPoint u h)) (fun _ => (unitPoint u h).le _) X y,
      response_eq h g,mul_assoc]
    rfl
  have p := div_pos (T.tp.trans_le T.td) T.tp
  have m : signedPacket W J T.t (T.δ/T.t) 0 = C := by
    rw [f _ (Gibbs.origin _ p.le),show z 0 = 0 from profile_zero,Complex.exp_zero,mul_one]

  refine ⟨by rw [m]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (common_pos W volume T.tp p).ne') nz,?_⟩
  intro X hx
  rw [f X hx,m]
  unfold z
  rw [profile_value hx]
  simp [PatchLaw.exponent,D']

theorem ExactSourceWith.forget {P₀ : JointSource l M → Prop}
    (a : ExactSourceWith P₀ s₂ E t b ε δ J) : ExactSource s₂ E t b ε δ J := by
  obtain ⟨T',c',G',h₁,h₂,h₃,h₄,_,h₅⟩ := a
  exact ⟨T',c',G',h₁,h₂,h₃,h₄,h₅⟩

end YMCS.Torus.Vacuum.Slice.Continuation

namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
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

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated

variable {q₀ : ℝ} {G₀ : Dens (fine l M)}
  {E₁ : Branch l M β τ (candidate i t β A G₀)}

open YMCS.SignedCover.TiltDisk

/-- At zero the low map reads the zero field. This follows directly from
the vanishing constant coefficient of each lifted row. -/
theorem reads_origin {G₁ : JointSource l M}
    (a : TestedRows s₁ B S V t z k R K G₁ L)
    (van : ∀ i, entry 0 (L i) = 0) : ReadsPoint S 0 0 := by
  refine ⟨zero_box,zero_box,?_⟩
  intro i
  have h := a.old (unitPoint 0 zero_box) i
  have eq : Sum.elim (0 : Slot l M → ℝ) (0 : AngleSlot M → ℝ) = 0 := by
    funext j
    cases j <;> rfl
  rw [joint_equality, ← eval_eq,eq,eval_eq _ _ zero_box,read_zero,van,
    unit_reading] at h
  simpa using h.symm

/-- The same source handles the signed packet, the entire real
prefactor family near arbitrary small low fields, and axial reversal. -/
def Common (B : Branch l M β τ A) (t z : ℝ) (k j : ℤ) (G : JointSource l M) : Prop :=
  ∃ (V : SeriesMat l M) (O : Op l M) (F : YMCS.AnalyticHistory.Family (fine l M)),
    frameAt B t V O ∧ Represents B O t z k j F G ∧ even G ∧ (∀ b, equality G G b) ∧ MovingReal G

theorem Common.moving {G : JointSource l M} (c : Common B t z k j G) : MovingReal G := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := c
  exact a

#print axioms Common.moving

theorem paid_common (old : Solved τ (fine l M) β C A) (pc : 0 < c) (cb : c < b)
    (ker : GoodKernel l q₀) (cov : Covers t q₀ b)
    (eq : s₂.r = s₁.r) (p : 0 ≤ T₀)
    (ready : TwoFields.Coarse.Ready s₂ (fixedAll s₁ k R K + T₀) T₁)
    (step : β*T₁.t^2 = (l.val:ℝ))
    (reg : J.Regular)
    (tag : Recorded t c b k book i ⟨fine l M,β,C,A,G₀⟩ J)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (move₀ : Move s₁ s₂ R K t c T₁.t T₁.δ B E₁ W₀)
    (i₀ : LawIndex) :
    ExactSourceWith (Common B t (scaleHigh s₂) (leftLevel k i₀) (rightLevel k i₀))
      s₂ E₁ t c T₁.t T₁.δ (component J i₀) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,core,gate,cover,margin,cap,
     rep,spec,pos,feed,st⟩ := move₀.data
  obtain ⟨x,e,h⟩ := paid_record tag bal hi
  have w := expanded_germ gate pc e pr i₀
  obtain ⟨live,_,density⟩ := w
  obtain ⟨⟨fit,centered,_⟩,D',inv⟩ := h i₀
  let F := x i₀
  have hb : 0 < β := pos_of_mul_pos_left (step.symm ▸ (show 0 < (l.val:ℝ) by positivity))
    (sq_nonneg _)
  obtain ⟨G₁,a₁,_⟩ := feed.2 (leftLevel k i₀)
  obtain ⟨G₂,a₂,_⟩ := feed.2 (rightLevel k i₀)
  obtain ⟨G₃,a₃,_⟩ := feed.2 0
  have r := joint_cost eq a₁ a₂ a₃ p fit
  have le : Combined.fixed s₁ (leftLevel k i₀) (rightLevel k i₀) R K ≤ fixedAll s₁ k R K :=
    Combined.below (fun i => Combined.fixed s₁ (leftLevel k i) (rightLevel k i) R K) i₀
  have y : TwoFields.Anchors s₂ (TwoFields.corners l M) (fixedAll s₁ k R K+T₀)
      (joined G₁ G₂ G₃ + TwoFields.inserted F _) :=
    ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
  rw [join_once] at y
  have zero := reads_origin a₁ (vanishing_lift gate rep pos feed.1)
  have f₁ := a₁.feed F D' feed.1 inv
  have f₂ := a₂.feed F D' feed.1 inv
  have f₃ := a₃.feed F D' feed.1 inv
  obtain ⟨O,frame⟩ := view f₁
  have pair := read_pair frame f₁ f₂ f₃ zero centered
  have rev := reverse old frame pair inv
  have w := rest_pair hb T₁.tp step gate rep density f₁ f₂ f₃ y
  exact keep_with gate cover core rep pr spec pos ker cov st (Forest.component_admitted reg i₀) live w
    (cap.trans_lt (mul_lt_mul_of_pos_right cb (positive_high s₂))) y ready
    ⟨_,O,F,frame,pair,rev,match_weight pair pair,
      (moving_real f₁).join (moving_real f₂) (moving_real f₃)⟩ margin cb

variable {I₀ : Laws (fine l M)} {F : Dens M} {hs : 0 ≤ heat τ ε}

theorem common_of_move
    (pre : PrefixBounds s₁ s₂ τ t b c R K δ r D T₀ k n z₀)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i+1 ≤ n)
    (plan : Axial.Schedule (Recorded t c b k book) s₁ s₂ R K t c τ (fun _ => δ) N β₀ k i
      ⟨fine l M,β,C,A,G₀⟩ I₀ J T)
    (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))
    (move₀ : Move s₁ s₂ R K t c ε δ B E₁ W₀)
    (tag : Recorded t c b k book (i+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
      (J.out W₀.cut hs)) :
    ExactSourceWith (Common B t (scaleHigh s₂) k 0) s₂ E₁ t c ε δ J.a := by
  have a := recorded_level tag
  have link : LinkCosts s₁ s₂ τ t c R K r D (z₀ i) (z₀ (i+1)).grid :=
    pre.spectrum i hi
  rw [← a] at link
  have old := (link (recorded_level (last_record plan)).symm move₀).1
  obtain ⟨q,ker,cv⟩ := pre.kernel
  have par := pre.params i hi
  rw [← a] at par
  obtain ⟨T₁,ready,temp,cut⟩ := par
  have e := equal_heat he sq temp
  have p : 0 ≤ T₀ :=
    (SpatialCost.nonneg _ _).trans ((bal.1 0 (Nat.zero_le _) .empty).1.1 0)
  subst ε δ
  exact paid_common old pre.live pre.strict ker cv pre.same p ready sq
    plan.run.forget.identifies.2.1 (last_record plan) bal (Nat.le_of_succ_le hi) move₀ .signed

#print axioms reads_origin
#print axioms paid_common
#print axioms common_of_move

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
