import RootSplit
import OccurrenceRange
import RootCount

/-!
# A log on each link, without differentiating

All the logs are computed from actual subsets of the high positions.
One may keep every monomial label independent, including the weights
on individual slots. Absolute convergence precedes the finite inversion.
-/

namespace YMCS.Masked
open Occurrence RootSplit CountableRows Vertices Activities MeasureTheory Finset
noncomputable section

variable {ι α E : Type*} [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E)

def mask (A : Finset ι) (v : α → ℂ) (a : α) :=
  if V.S a ⊆ A then v a else 0

omit [Fintype ι] [BorelSpace E] in
theorem price (A : Finset ι) {v : α → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1) (i : α) :
    ‖mask V A v i‖ ≤ 1 := by
  unfold mask
  split
  · exact hv i
  · simp

omit [BorelSpace E] in
theorem restrict (A B : Finset ι) (v : α → ℂ) :
    actual V P μ B (mask V A v) = actual V P μ (A ∩ B) v := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun X => ?_
  dsimp only
  congr 1
  apply tsum_congr
  intro a
  simp only [subset_inter_iff,mask]
  split_ifs <;> first | rfl | simp_all

omit [Fintype ι] [BorelSpace E] in
theorem masked (A : Finset ι) (v : α → ℂ) (m : α →₀ ℕ) :
    power (mask V A v) m =
      if sites V.S m.support ⊆ A then power v m else 0 := by
  split
  · next h =>
    unfold power Finsupp.prod
    apply prod_congr rfl
    intro i hi
    simp only [mask,if_pos ((term_sub V.S hi).trans h)]
  · next h =>
    obtain ⟨x,hx,miss⟩ := not_subset.mp h
    obtain ⟨i,hi,hit⟩ := mem_sites.mp hx
    unfold power Finsupp.prod
    apply prod_eq_zero hi
    have bad : ¬V.S i ⊆ A := fun sub => miss (sub hit)
    simp only [mask,if_neg bad,zero_pow (Finsupp.mem_support_iff.mp hi)]

def group (c : (α →₀ ℕ) → ℂ) (T : Finset ι) :=
  ∑' m, if T = sites V.S m.support then c m else 0

omit [Fintype ι] [BorelSpace E] in
theorem pieces {c : (α →₀ ℕ) → ℂ} (hc : Summable c) (T : Finset ι) :
    HasSum (fun m => if T = sites V.S m.support then c m else 0) (group V c T) := by
  apply Summable.hasSum
  apply (hc.indicator {m | T = sites V.S m.support}).congr
  intro m
  simp [Set.indicator]

omit [Fintype ι] [BorelSpace E] in
theorem collect {c : (α →₀ ℕ) → ℂ} (hc : Summable c) (A : Finset ι) :
    HasSum (fun m => if sites V.S m.support ⊆ A then c m else 0) (zeta (group V c) A) := by
  let f (T : Finset ι) (m : α →₀ ℕ) := if T = sites V.S m.support then c m else 0
  have h : ∀ T ∈ A.powerset, HasSum (f T) (group V c T) := fun T _ => pieces V hc T
  have sums := hasSum_sum (s := A.powerset) (a := group V c) (f := f) h
  apply sums.congr_fun
  intro m
  simp [f]

def values (v : α → ℂ) (x : ι) (m : α →₀ ℕ) :=
  power v m * coeff V P μ univ x m

def parts (v : α → ℂ) (x : ι) := group V (values V P μ v x)

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (v : α → ℂ) (hv : ∀ a, ‖v a‖ ≤ 1)

omit [Countable α] in
theorem empty : actual V P μ ∅ v = 1 := by
  letI := Conditioned.prob μ (div_pos (P.tp.trans_le P.td) P.tp)
  have e (a : α) : ¬V.S a ⊆ ∅ := fun he =>
    notMem_empty _ (he (V.incl a ⟨0,V.count a⟩))
  simp [actual,e,Conditioned.product]

include dim row slack hv

theorem localSum (x : ι) (A : Finset ι) :
    zeta (parts V P μ v x) A = delta (fun B => actual V P μ B v) x A := by
  obtain ⟨_,_,h⟩ := coefficients V P μ dim row slack (mem_univ x)
  have s : Summable (values V P μ v x) := (h v hv).2.2.summable
  have sum := (h _ (price V A hv)).2.2
  have e : A ∩ univ.erase x = A.erase x := by ext; simp; tauto
  rw [restrict,restrict,inter_univ,e] at sum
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
    rw [restrict,inter_univ] at nz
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

theorem size (x : ι) :
    ‖part (parts V P μ v) x‖ ≤ (P.t/P.u)^2 := by
  obtain ⟨s,b,_⟩ := coefficients V P μ dim row slack (mem_univ x)
  rw [← (formula V P μ dim row slack v hv x).tsum_eq]
  refine le_trans (tsum_of_norm_bounded s.hasSum ?_) b
  intro m
  have e : ‖power v m‖ ≤ 1 := (character v hv).le m
  rw [norm_div,values,norm_mul,Complex.norm_natCast]
  by_cases h : (sites V.S m.support).card = 0
  · simp [h]
  have k : (1:ℝ) ≤ (sites V.S m.support).card :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact (div_le_self (by positivity) k).trans (mul_le_of_le_one_left (norm_nonneg _) e)

end
end YMCS.Masked
