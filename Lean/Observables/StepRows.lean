import RowTravel
import RowParent

/-!
# One uniform link contraction yields a chart for every intermediate grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}


abbrev Moves (l : ℕ+) (N : Shape) :=
  ∀ i, Field (subGrid l N i) → AngleSlot (subGrid l N (i+1)) → ℝ

def fee (p : Setup l τ k) (q : ℝ) := moveFactor p ^ 2 * q

structure Steps (p : Setup l τ k) (V : Views l N) (B : Moves l N)
    (q : ℝ) (d : ℕ) : Prop where
  small : 0 ≤ q
  strict : fee p q < 1
  start : ∃ X : Atlas l N, StageRead p (atlasStage l N X 0) (V 0)
  step : ∀ i < d, Travel p (B i) (priorSite l N i) q
  traj : ∀ i < d, ∀ U, InPatch p U → V (i+1) U = B i (view p (V i) U)

variable {B : Moves l N}

lemma fee_nonnegative (p : Setup l τ k) (z : 0 ≤ q) : 0 ≤ fee p q :=
  mul_nonneg (sq_nonneg _) z

lemma Steps.bound (v : Steps p V B q d) : q ≤ 1 := by
  have h : 1 ≤ moveFactor p := Real.one_le_exp (by
    have z := p.s₂.disk.data.pos
    positivity)
  exact (le_mul_of_one_le_left v.small (one_le_pow₀ h)).trans v.strict.le

lemma LocalRead.fee_at (X : Atlas l N) {x : Site (subGrid l N n)}
    {y : Site (subGrid l N i)} {f : Field (subGrid l N i) → ℂ}
    (h : parent (dilation l n) N x = parent (dilation l i) N y)
    (v : LocalRead p y C f) :
    inputFee p (atlasStage l N X i) (rowCost p n N x) (fee p C) f := by
  obtain ⟨F,c,e⟩ := v
  exact ⟨y,F,_,sq_nonneg _,common_parent p h,
    mul_le_mul_of_nonneg_left c (sq_nonneg _),e⟩

lemma input_series {R : ClassicalLift.Stage (AngleSlot N)} {W : Weight (AngleSlot N →₀ ℕ)}
    {A : Field N → AngleSlot R.M → ℝ} {g : Field R.M → ℂ}
    (s : StageRead p R A) (z : inputFee p R W C g) :
    ∃ F, cost W F ≤ C ∧ FieldSeries p.t p.c (g ∘ view p A) F := by
  obtain ⟨x,F,r,u,h,b,c⟩ := z
  have y := s.pull c
  refine ⟨_,?_,y⟩
  have a : Gain R p.s₂.disk.data.pos 0 C W
      (subst F (atSlot AnalyticHistory.tail AnalyticHistory.axis AnalyticHistory.color R.A)) :=
    ⟨x,F,r,u,h,b,fun _ h => False.elim (Nat.not_lt_zero _ h),rfl⟩
  simpa using a.bound zero_le_one le_rfl s.unit

theorem Steps.room (v : Steps p V B q d) (X : Atlas l N) :
    StepRoom p (atlasStage l N X) V d (fee p q) := by
  intro i h a x j
  have t := v.step i h
  refine ⟨_,LocalRead.fee_at X (prior_parent x).symm (t.rows a x j),?_,?_⟩
  · change angleEntry (B i) a x j (1 : Field (subGrid l N i)) = 0
    simp [angleEntry,t.unit]
  intro U z
  simp only [angleEntry,v.traj i h U z]
  rfl

theorem Steps.read (v : Steps p V B q d) :
    ∃ X : Atlas l N, ∀ i ≤ d, StageRead p (atlasStage l N X i) (V i) := by
  have aux (i) (h : i ≤ d) : ∃ X : Atlas l N, StageRead p (atlasStage l N X i) (V i) := by
    induction i with
    | zero => exact v.start
    | succ i ih =>
      obtain ⟨L,b⟩ := ih (Nat.le_of_succ_le h)
      have e (a) (x : Site (subGrid l N (i+1))) (j) :
          ∃ Z, cost (rowCost p (i+1) N x) Z ≤ 1 ∧
            FieldSeries p.t p.c (angleEntry (V (i+1)) a x j) Z := by
        obtain ⟨g,z,_,t⟩ := v.room L i h a x j
        obtain ⟨F,c,r⟩ := input_series b z
        exact ⟨F,c.trans v.strict.le,chart_equal r (fun U w => (t U w).symm)⟩
      choose Y a c using e
      let X : Atlas l N := Function.update L (i+1) Y
      have k : X (i+1) = Y := Function.update_self _ _ _
      refine ⟨X,?_,?_,?_⟩
      · intro r x j
        change cost _ (X (i+1) r x j) ≤ 1
        rw [k]
        exact a r x j
      · intro U s
        rw [v.traj i h U s]
        exact (v.step i h).small _ ⟨_,b.box U s,rfl⟩
      intro r x j
      change FieldSeries _ _ _ (X (i+1) r x j)
      rw [k]
      exact c r x j
  choose! Y a using aux
  exact ⟨fun i => Y i i,fun i h => a i h⟩

#print axioms fee_nonnegative
#print axioms Steps.bound
#print axioms LocalRead.fee_at
#print axioms input_series
#print axioms Steps.room
#print axioms Steps.read

end YMCS.Marked.XJ.Match.Compatible.LocalLift
