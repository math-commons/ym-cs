import ParityPoleReality
import LoopMarkedFilter
import JetSourceRead
/-!
# Reading a sector of the joint source at zero low field

The first argument of the selector is the grade and the second is
the high-field degree. The classical and regular selectors differ by
the two powers in the classical prefactor.
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Degrees YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.RootCount YMCS.Vertices Comparison
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {m H ξ t z : ℝ} {s : Scale l m H}
    {x : Slot l M → ℝ} {k j : ℤ} {G : JointSource l M}

open WilsonLoop.Marked (retain retain_entry retain_price)

def jetSector (Q : ℕ → ℕ → Prop) (G : JointSource l M) : JointSource l M :=
  fun i => retain (fun n => Q (deg (TwoFields.high n) - surplus i)
    (deg (TwoFields.high n))) (G i)

lemma jetSector_bound (Q : ℕ → ℕ → Prop)
    (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G) :
    TwoFields.Anchors s (TwoFields.corners l M) ξ (jetSector Q G) := by
  constructor
  · exact fun i => (retain_price _ _ _).trans (a.price i)
  intro i n h
  rw [jetSector,retain_entry,a.starts i n h,ite_self]

theorem jetSector_value (Q : ℕ → ℕ → Prop) (b : ℝ) (hx : Propagation.Box x) :
    val (jetSector Q G) b x =
      (↑(b^2):ℂ)⁻¹ * evaluate (unitPoint x hx)
        (Degrees.select (fun d => Q (d-2) d) (polePart (cut G))) +
      evaluate (unitPoint x hx) (Degrees.select (fun d => Q d d) (regular (cut G))) := by
  have p : polePart (cut (jetSector Q G)) =
      Degrees.select (fun d => Q (d-2) d) (polePart (cut G)) := by
    apply Degrees.same
    intro n
    by_cases y : Q (deg n - 2) (deg n) <;>
      simp only [polePart,cut,entry_finite,read,jetSector,retain_entry,(split n).1,
        surplus,Sum.elim_inl,select_entry,y,if_true,if_false,sum_const_zero]
  have r : regular (cut (jetSector Q G)) =
      Degrees.select (fun d => Q d d) (regular (cut G)) := by
    apply Degrees.same
    intro n
    by_cases y : Q (deg n) (deg n) <;>
      simp only [regular,cut,entry_finite,read,jetSector,retain_entry,(split n).1,
        surplus,Sum.elim_inr,Nat.sub_zero,select_entry,y,if_true,if_false,sum_const_zero]
  rw [val_eq _ hx,← evaluation,separate,p,r]

open YMCS.AnalyticHistory
theorem jetSector_read (Q : ℕ → ℕ → Prop) {P : Parameters}
    (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G) (ok : Tuning s ξ P)
    (X : Modes l M) (hx : ∀ i, ‖X i‖ ≤ P.δ/P.t) :
    let c := TwoFields.corners l M
    let V := TwoFields.input s c G
    (∑' i, if Q (V.p i) (V.d i) then
      BoundMarks.vacuumFactor s c i * V.term P X i else 0) =
      val (jetSector Q G) P.t (atSource s P X) := by
  have b := atSource_small s P X hx ok
  have e : Conversion.coord (unitPoint (0 : AngleSlot M → ℝ) zero_box) = 0 := by
    funext j
    simp [Conversion.coord,unitPoint,Occurrence.point]
  dsimp only
  rw [val_eq _ b,evaluateSource]
  simp only [e]
  rw [← (TwoFields.exp_labels _ _ _ (jetSector_bound Q a) (TwoFields.joint_unit b (u:=0) (by simp)) P.t).tsum_eq]
  apply tsum_congr
  intro i
  rw [BoundMarks.vacuumFactor,TwoFields.actual_term _ _ _ i X hx,
    TwoFields.addend,TwoFields.addend,jetSector,retain_entry]
  change (if Q (deg (TwoFields.high i.val.2) - surplus i.val.1) (deg (TwoFields.high i.val.2))
    then _ else _) = _
  split
  · rfl
  rw [mul_zero,mul_zero]

#print axioms jetSector_value
#print axioms jetSector_read

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
