import LoopTimePanelWords
/-!
# Mixed site kernels stay bounded along the same ultrafilter, independently of packet length
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Panel

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

variable {ι : Type} [Fintype ι]

lemma positive (v : ι → Labelled) :
    ∀ᶠ i in (u : Filter Index), LinkRP.formPositive (fun x y => observed C l i (v y) (v x)) := by
  filter_upwards [a.timed.grows.thermal,eventually_all.mpr fun j => early e a (v j)] with i h q
  exact site_positive h (between C l i ∘ v) q

lemma contract (v : ι → Labelled) (j : ℕ) :
    ∀ᶠ i in (u : Filter Index), LinkRP.formPositive (fun x y =>
      observed C l i (v y) (v x) - observed C l i (label j (v y)) (label j (v x))) := by
  filter_upwards [a.timed.grows.thermal,eventually_all.mpr fun k => early e a (v k)] with i h q
  exact site_contract h (between C l i ∘ v) q (C i j)

lemma shorter (x : Labelled) :
    ∀ᶠ i in (u : Filter Index),
      (observed C l i x x).re ≤ (observed C l i (unmarked x) (unmarked x)).re := by
  obtain ⟨d,z⟩ := x
  induction d with
  | nil => exact Eventually.of_forall fun _ => le_rfl
  | cons j d h =>
    filter_upwards [h,contract e a (fun _ : Unit => (d,z)) j] with i b p
    exact le_trans (sub_nonneg.mp (Complex.nonneg_iff.mp (LinkRP.diag_pos p ())).1) b

omit e in
lemma base_limit (x : Seed) :
    ∃ v, Tendsto (fun i => observed C l i (plain x) (plain x)) u (𝓝 v) := by
  cases x with
  | inl v =>
    refine ⟨_,(Local.converge a.clovers (v.offset (-1)) v).congr (fun i => ?_)⟩
    exact (site_clover _ _ _ _).symm
  | inr v =>
    refine ⟨_,(a.timed.kernel v.word v.word).congr (fun i => ?_)⟩
    exact (site_read C l i v v).symm

lemma diag_bounds (x : Labelled) : ∃ B : ℝ, ∀ᶠ i in (u : Filter Index),
    0 ≤ (observed C l i x x).re ∧ (observed C l i x x).re ≤ B := by
  obtain ⟨v,q⟩ := base_limit a x.2
  have b := (Complex.continuous_re.tendsto _).comp q
  refine ⟨v.re+1,?_⟩
  filter_upwards [shorter e a x,positive e a (fun _ : Unit => x),
    b.eventually_lt_const (lt_add_one _)] with i h p t
  exact ⟨(Complex.nonneg_iff.mp (LinkRP.diag_pos p ())).1,h.trans t.le⟩

theorem obs_limit (x y : Labelled) :
    ∃ z, Tendsto (fun i => observed C l i x y) u (𝓝 z) := by
  obtain ⟨B,p⟩ := diag_bounds e a x
  obtain ⟨D,q⟩ := diag_bounds e a y
  refine bounded_limit (U:=u) (B:=Real.sqrt (D*B)) ?_
  filter_upwards [p,q,positive e a ![y,x]] with i k h t
  apply Real.le_sqrt_of_sq_le
  exact (LinkRP.schwarz t 0 1).trans (mul_le_mul h.2 k.2 k.1 (h.1.trans h.2))

end Panel
end Mixed

#print axioms Mixed.Panel.positive
#print axioms Mixed.Panel.contract
#print axioms Mixed.Panel.shorter
#print axioms Mixed.Panel.base_limit
#print axioms Mixed.Panel.diag_bounds
#print axioms Mixed.Panel.obs_limit

end YMCS.Torus.WilsonLoop.Time
