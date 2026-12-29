import LoopMarkedNatural

/-!
# The accepted angle rows, with independent external marks on the actual displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)

open YMCS.MeanSeries
open ScoreRows.Propagation.Assembly.Moving
variable {U : Type}

variable (L : JointLift l M)
def outSite (q₀ : U → Point (fine l M) 1) :=
  Sum.elim (TwoFields.corners l M) q₀

def inSite (q₀ : U → Point (fine l M) 1) :=
  Sum.elim (locate ∘ (AnalyticHistory.tail (M:=fine l M))) q₀

lemma tag_unit (q₀ : U → Point (fine l M) 1) (h : UnitRows p hσ a S) :
    UnitRows (Sum.elim p q₀) hσ (Sum.elim a q₀) (tagged S U) := by
  rintro (i|i)
  · exact (rename_charge p hσ a q₀ i (S i)).trans (h i)
  exact (tag_price p hσ i q₀).le

include c in
lemma lift_unit (r : ReadsLift s E t b ε δ L) :
    UnitRows (TwoFields.corners l M) hσ (locate ∘ AnalyticHistory.tail) L := by
  have k : 2*σ * (1/(l.val:ℝ)) ≤ s.r := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    unfold rateOut at c
    linarith
  intro i
  refine le_trans ?_ (r.accepts i)
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (SpatialCost.converges _ _)
  intro m
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right k Metric.diam_nonneg)

include c in
theorem tagged_unit (q₀ : U → Point (fine l M) 1) (r : ReadsLift s E t b ε δ L) :
    UnitRows (outSite q₀) hσ (inSite q₀) (tagged L U) :=
  tag_unit _ _ _ _ q₀ (lift_unit c hσ L r)

open Comparison

theorem tagged_motion (r : ReadsLift s E t b ε δ L)
    (d : Here E (includeLow (AngleSlot M) U) t b) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ∃ y : AngleSlot (fine l M) → ℝ, ‖y‖ ≤ b ∧
      Equivalent (displaced d.form ε X) (expPoint t y) ∧
      rowAt (tagged L U) (highArgument (scaleHigh s) ε X) d.x =
        Sum.elim (rc y) (d.x ∘ Sum.inr) := by
  obtain ⟨k,v,hv,hh,j⟩ := r.motion d.v d.small d.form X hX
  refine ⟨v,hv,hh,?_⟩
  have a : d.x ∘ Sum.inl = rc d.v := funext d.matchAt
  have e : ∀ i, |Sum.elim (highArgument (scaleHigh s) ε X) d.v i| ≤ 1 := by
    rintro (i|i)
    · exact unit_box (k.trans r.room.le) i
    exact unit_box (d.small.trans r.room.le) i
  funext i
  cases i with
  | inr i => exact tagged_ext _ _ _ _
  | inl i =>
    rw [tagged_low,a]
    have c : TwoFields.combined (highArgument (scaleHigh s) ε X) (rc d.v) =
        rc (Sum.elim (highArgument (scaleHigh s) ε X) d.v) := by
      funext z; cases z <;> rfl
    rw [rowAt,c]
    exact j e i

#print axioms tag_unit
#print axioms lift_unit
#print axioms tagged_unit
#print axioms tagged_motion
end YMCS.Torus.WilsonLoop.Marked
