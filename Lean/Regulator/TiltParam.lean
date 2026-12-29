import TiltSingle
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open Vertices Gibbs MeasureTheory
variable {ι J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
  {N b : ℝ} {A : Conditioning.Cover ι J N} {z w : ℂ}
variable [Fintype ι] [LinearOrder ι]
open Finset

open Occurrence
variable [Countable α] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

variable {X : Type} [TopologicalSpace X] {u : X → α → ℂ}

omit [Countable α] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] [Fintype ι] [LinearOrder ι] in
lemma power_param (h : ∀ i, Continuous (fun x => u x i)) (m : α →₀ ℕ) :
    Continuous (fun x => power (spin V (u x) z) m) := by
  simp only [power,Finsupp.prod]
  apply continuous_finsetProd
  intro a _
  apply Continuous.pow
  unfold spin rotate
  have c := h a
  fun_prop

theorem adjust_cont (r : Room P) (t : ∀ x, Local V P (u x) A b)
    (dim : Module.finrank ℝ E = 3) (h : ∀ i, Continuous (fun x => u x i))
    (p : ‖z‖ ≤ 5) :
    Continuous (fun x => logSum μ (amplified V) r.more (spin V (u x)) z) := by
  rcases isEmpty_or_nonempty X with q|q
  · exact continuous_of_discreteTopology
  obtain ⟨a⟩ := q
  apply continuous_finsetSum
  intro i _
  let W := amplified V
  have g := (coefficients W r.more μ dim (amplified_row r (t a).row) r.slack (mem_univ i)).1
  let D (m : α →₀ ℕ) : ℂ := ((Activities.sites W.S m.support).card : ℂ)
  refine continuous_tsum
    (f := fun m x => Masked.values W r.more μ (spin V (u x) z) i m / D m) ?_ g ?_
  · intro m
    exact ((power_param h m).mul continuous_const).div_const _
  intro m x
  have k := (character (spin V (u x) z) (spinning r (t x) p).unit).le m
  simp only [D,Masked.values,norm_div,norm_mul,Complex.norm_natCast]
  by_cases e : (Activities.sites W.S m.support).card = 0
  · simp [e]
  have l : (1:ℝ) ≤ (Activities.sites W.S m.support).card :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
  exact (div_le_self (by positivity) l).trans (mul_le_of_le_one_left (norm_nonneg _) k)


lemma branch_cont (r : Room P) (t : ∀ x, Local V P (u x) A b)
    (dim : Module.finrank ℝ E = 3) (h : ∀ i, Continuous (fun x => u x i)) :
    Continuous (fun x => signedBranch μ V r (u x) I) := by
  have p := adjust_cont μ r t dim h (z := (0:ℝ)) (by norm_num)
  exact (adjust_cont μ r t dim h (z := I) (by norm_num)).sub
    (p.sub (continuous_ofReal.comp (continuous_re.comp p)))

end TiltDisk
end YMCS.SignedCover
end
