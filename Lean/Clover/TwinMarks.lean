import TwinComparison
/-!
# Coupled link observables that allow a simultaneous reversal
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum
structure Factor where
  val : SU × SU → ℝ
  cont : Continuous val
  unit : ∀ x, |val x| ≤ 1
  flip : ∀ x y, val (x⁻¹,y⁻¹) = val (x,y)

def radial (n : ℕ) : Factor where
  val x := soft (x.1*x.2⁻¹)^n
  cont := (q_cont.comp (continuous_fst.mul continuous_snd.inv)).pow _
  unit x := by
    rw [abs_of_nonneg (pow_nonneg (q_range _).1 _)]
    exact pow_le_one₀ (q_range _).1 (q_range _).2
  flip x y := by
    simp only [inv_inv]
    have e : soft (x⁻¹*y) = soft (y*x⁻¹) := by
      unfold soft defect
      change 1 - (1 - ((x⁻¹).val*y.val).trace.re / 2)/2 = _
      rw [Matrix.trace_mul_comm]
      rfl
    rw [e, expand, expand]
    exact congrArg (fun a : ℝ => a^n) (sum_congr rfl fun _ _ => mul_comm _ _)

variable (D : Factor)
def linked (s : Pattern N) (U : Both N) (i : Place N) :=
  if s i then D.val (U.1 i,U.2 i) else 1

def all (s : Pattern N) (U : Both N) := ∏ i, linked D s U i

lemma continuous_link (s : Pattern N) (i : Place N) :
    Continuous (fun U => linked D s U i) := by
  unfold linked
  split
  · exact D.cont.comp (((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd))
  exact continuous_const

lemma all_cont (s : Pattern N) : Continuous (all D s) :=
  continuous_finsetProd _ fun i _ => continuous_link _ _ i

variable (c : Cut N)
def wall (s : Pattern N) (B : Both N) := c.shared false (linked D s B)
def interior (s : Pattern N) (U : Both N) := c.interior false (linked D s U)

lemma inside_cont (s : Pattern N) : Continuous (interior D c s) := by
  unfold interior Cut.interior
  refine continuous_finsetProd _ fun i _ => ?_
  split
  · exact continuous_link _ _ _
  exact continuous_const

lemma on_wall (s : Pattern N) (B : Both N) : |wall D c s B| ≤ 1 := by
  rw [wall,Cut.shared,Finset.abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
  simp only [linked]
  split_ifs <;> first | exact D.unit _ | exact abs_one.le

#print axioms radial
#print axioms on_wall

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
