import TiltFactors
import SameAnalyticBall
import GibbsRegulator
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
variable [LinearOrder (Free l M)]
  (j : GoodKernel l q₀) (c₀ : Covers t q₀ d₀)
  (a : Preserves Y V L t (scaleHigh s₂))
  (adm : Slice.Admitted J) (input₀ : PatchLive J t d₀)
  (inc : Unnormalized J Y V G t (scaleHigh s₂) τ T.t)
  (cap : T.δ < d₀ * scaleHigh s₂)
  (bound : TwoFields.Anchors s₂ (TwoFields.corners l M) ξ G)
  (ready : TwoFields.Coarse.Ready s₂ ξ T)
open TwoFields YMCS.SignedCover.TiltDisk

/-- Include the exact stationary determinant and every Gaussian and
Haar factor in the packet. -/
def signedPacket {A : Field (fine l M) → ℝ} {U : Field (fine l M)} {V : Field M}
    (W : Form (Slice.bare l M τ A V U)) (J : Field (fine l M) → ℂ)
    (t R : ℝ) (X : Modes l M) :=
  (common volume W t R : ℂ)*ratioWeight W J t X

variable {L' : Type} {n : ℝ} (geo₀ : Conditioning.Cover (Free l M) L' n)
  (distances : ∀ i j, geo₀.d i j = dist (anchor l M i) (anchor l M j))

include gate cover core rep pr spec pos j c₀ a adm input₀ inc cap bound ready distances in
theorem signed_source {b : ℝ} (p₁ : b < d) (p₂ : b < d₀) :
    ∃ H : AngleBox M b → ℂ, Continuous H ∧ ∀ x : AngleBox M b, ∀ W : CoreForm E t x.val,
      Selected volume geo₀ (rateOut s₂) (T.δ/T.t)
        (signedPacket W J T.t (T.δ/T.t)) (H x) := by
  have h₁ := (p₁.trans cover.2.1).le
  let U (x : AngleBox M b) := Conversion.coord (unitPoint x.val (unit_box (x.property.trans h₁)))
  let y (x : AngleBox M b) := factors s₂ (corners l M) (U x)
  let r : YMCS.SignedCover.TiltDisk.Room T := ⟨ready.tilt,ready.room⟩
  have loc (x : AngleBox M b) : Gibbs.Local (input s₂ (corners l M) G) T (y x) geo₀ (rateOut s₂) :=
    local_input s₂ (corners l M) G geo₀ bound ready.toTuning (U x)
      (fun _ => (unitPoint x.val (unit_box (x.property.trans h₁))).le _) distances
  refine ⟨_,branch_cont volume r loc triple_dim (factor_cont s₂ h₁),?_⟩
  intro x W
  let u := x.val
  have hu : ‖u‖ < d := x.property.trans_lt p₁
  have h₀ : ‖u‖ < d₀ := x.property.trans_lt p₂
  have wz : ‖(0 : Slot l M → ℝ)‖ < d₀ := by simpa using c₀.1
  have nz : J (E.center (expPoint t u)) ≠ 0 := by
    obtain ⟨y,g,e⟩ := a u 0 (h₀.trans c₀.2.1) (wz.trans c₀.2.1)
    rw [center_readback gate cover core hu rep,← at_rest Y V t (scaleHigh s₂),← adm.inv g,← e]
    exact input₀.2 _ (y.trans_lt (max_lt h₀ wz))
  have h := unit_box (hu.trans cover.2.1).le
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
  refine ⟨m.symm ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr (common_pos W volume T.tp p).ne') nz,
    z,_,?_,disk volume r (loc x) (coordinateBounds s₂ _ G) triple_dim,rfl,fun X hx => (f X hx).trans (by rw [m])⟩
  exact YMCS.SignedCover.TiltDisk.test r (loc x) (coordinateBounds s₂ _ G) triple_dim (rate_pos s₂).le

end
end YMCS.Torus.Vacuum.Slice.Continuation
