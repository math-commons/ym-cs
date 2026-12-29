import EvenBareSuppress
/-!
# The paired probability of leaving a plaquette cap
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}

open LocalDet Vacuum.Forest
namespace Positive
variable {β t r D : ℝ} {k : ℤ} {a : ℝ → ℝ}


def small (N : Shape) (r : ℝ) := {U : Field N | ∀ e, mark true e U ≤ 2*r}

theorem closed (N : Shape) (r : ℝ) : IsClosed (small N r) := by
  simp only [small,Set.setOf_forall]
  exact isClosed_iInter fun e => isClosed_le (mark_cont _ e) continuous_const

lemma cost_int (N : Shape) (β : ℝ) (k : ℤ) (hr : 0 < r) (e : Place N) :
    Integrable (fun U => paired β k U * ramp r (mark true e U)) (prior N) := by
  exact (((gauge_continuous β).mul ((determinant_continuous k).norm.pow 2)).mul
    ((ramp_bad hr).cont.comp (mark_cont true e))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

lemma union (β : ℝ) (k : ℤ) (hr : 0 < r) (U : Field N) :
    (small N r)ᶜ.indicator (paired β k) U ≤
      ∑ e, paired β k U * ramp r (mark true e U) := by
  have h (e : Place N) : 0 ≤ paired β k U * ramp r (mark true e U) :=
    mul_nonneg (paired_nonneg _ _ _) ((ramp_bad hr).lo _)
  by_cases j : U ∈ small N r
  · rw [Set.indicator_of_notMem (not_not.mpr j)]
    exact sum_nonneg fun i _ => h i
  rw [Set.indicator_of_mem (Set.mem_compl j)]
  simp only [small,Set.mem_setOf_eq,not_forall,not_le] at j
  obtain ⟨e,f⟩ := j
  have t := single_le_sum (s:=univ) (f:=fun i => paired β k U * ramp r (mark true i U))
    (fun i _ => h i) (mem_univ e)
  rwa [ramp_one hr f.le,mul_one] at t

theorem tail (l : EvenBox N) (p : Prices 1 D) (hr : 0 < r) (b : 1 ≤ β)
    (t₀ : t ≤ β*r)
    (u : 2*(overhead k+Mirror.bill k D β) ≤ β*r-t) :
    (∫ U in (small N r)ᶜ, paired β k U ∂prior N) ≤
      (Fintype.card (Place N):ℝ)*exp (-t) * Mirror.positive N β k := by
  have m := (closed N r).measurableSet.compl
  rw [← integral_indicator m]
  refine (integral_mono ((paired_integrable β k).indicator m)
    (integrable_finsetSum univ fun e _ => cost_int N β k hr e) (union β k hr)).trans ?_
  rw [integral_finsetSum univ (fun e _ => cost_int N β k hr e)]
  refine (sum_le_sum fun e _ => single l p hr b t₀ u e).trans ?_
  simp [mul_assoc]

end Positive

#print axioms Positive.closed
#print axioms Positive.cost_int
#print axioms Positive.union
#print axioms Positive.tail

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
