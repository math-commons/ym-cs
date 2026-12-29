import MixedConnected
import TaylorLog
/-!
# Allocation of the logarithm to individual sites

We reuse the corresponding upstream constructions with the mixed row
estimate. All supports, coefficients, values and integrals are unchanged.
-/
set_option autoImplicit false
namespace YMCS.Mixed
open Masked
open Occurrence RootSplit CountableRows Vertices Activities MeasureTheory Finset
noncomputable section

variable {ι α E : Type*} [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E)

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (v : α → ℂ) (hv : ∀ a, ‖v a‖ ≤ 1)

include dim row slack hv

theorem localSum (x : ι) (A : Finset ι) :
    zeta (parts V P μ v x) A = delta (fun B => actual V P μ B v) x A := by
  obtain ⟨_,_,h⟩ := coefficients V P μ dim row slack (mem_univ x)
  have s : Summable (values V P μ v x) := (h v hv).2.2.summable
  have sum := (h _ (price V A hv)).2.2
  have e : A ∩ univ.erase x = A.erase x := by ext; simp; tauto
  rw [Masked.restrict,Masked.restrict,inter_univ,e] at sum
  apply (collect V s A).unique
  apply sum.congr_fun
  intro m
  rw [masked]
  simp only [values,ite_mul,zero_mul]

theorem data :
    Data (fun B => actual V P μ B v) (parts V P μ v) where
  empty := empty V P μ v
  nz := by
    intro A
    rcases eq_empty_or_nonempty A with e|⟨x,hx⟩
    · rw [e,empty]; exact one_ne_zero
    exact ((coefficients V P μ dim row slack hx).2.2 v hv).1
  localSum := localSum V P μ dim row slack v hv
  price := by
    intro x A
    by_cases h : x ∈ A
    · obtain ⟨s,b,k⟩ := coefficients V P μ dim row slack h
      have l : ‖delta (fun B => actual V P μ B v) x A‖ ≤ ∑' m, ‖coeff V P μ A x m‖ := by
        unfold delta
        rw [← (k v hv).2.2.tsum_eq]
        refine tsum_of_norm_bounded s.hasSum fun m => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((character v hv).le m)
      have up := P.tp.trans slack
      exact l.trans (b.trans (pow_le_one₀ (div_nonneg P.tp.le up.le)
        ((div_le_one up).mpr slack.le)))
    obtain ⟨_,_,k⟩ := coefficients V P μ dim row slack (mem_univ x)
    have nz := (k _ (price V A hv)).1
    rw [Masked.restrict,inter_univ] at nz
    rw [delta,erase_eq_of_notMem h,div_self nz,Complex.log_one,norm_zero]
    exact zero_le_one

theorem reconstruct :
    Complex.exp (∑ x, part (parts V P μ v) x) = actual V P μ univ v :=
  allocate (data V P μ dim row slack v hv)

theorem formula (x : ι) :
    HasSum (fun m => values V P μ v x m / (sites V.S m.support).card)
      (part (parts V P μ v) x) := by
  have hc : Summable (values V P μ v x) :=
    ((coefficients V P μ dim row slack (mem_univ x)).2.2 v hv).2.2.summable
  let f (T : Finset ι) (m : α →₀ ℕ) :=
    (if T = sites V.S m.support then values V P μ v x m else 0) / T.card
  let a (T : Finset ι) := parts V P μ v x T / T.card
  have h : ∀ T ∈ univ.powerset, HasSum (f T) (a T) :=
    fun T _ => (pieces V hc T).div_const T.card
  apply (hasSum_sum (s := univ.powerset) (a := a) (f := f) h).congr_fun
  intro m
  rw [sum_eq_single_of_mem (sites V.S m.support) (mem_powerset.mpr (subset_univ _))]
  · simp [f]
  · intro T _ ne
    simp [f,ne]


end
open TaylorLog
open Finset Occurrence RootSplit Masked CountableRows Vertices MeasureTheory
open AbsoluteSeries Evaluation RootError
noncomputable section

variable {ι α J E Y : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (a : α → J →₀ ℕ) (x : ι)

include dim row slack
variable {v w : α → ℂ}

omit [DecidableEq α] in
theorem pieces (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    HasSum (fun m => power u (Background.total a m) * piece V P μ x v m)
      (value V P μ a x u v) := by
  have d : ∀ i, ‖decorate a u v i‖ ≤ 1 := fun i =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((character u hu).le (a i)) (norm_nonneg _) (hv i))
  exact (formula V P μ dim row slack (decorate a u v) d x).congr_fun (fun m => (term V P μ a x u hu v m).symm)


#print axioms reconstruct
#print axioms formula
#print axioms pieces
end
end YMCS.Mixed
