import LoopTimeRectProbe
/-!
# Uniform boundedness on the short boxes used for swapping two slabs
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

namespace Rectangle

open Corridor (Cutoff doubled_test)
open Chains (Chain Delay)
variable {v : Local} {s : ℝ≥0} {r : ℕ}
variable (h : Scalar l r) (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)

include h e in
lemma bounded (v : Local) (z : ℂ) :
    ∃ M : ℝ, ∀ᶠ i in (u : Filter Index), ∀ p : 0 < i.1,
      sq l (z • evaluate v l (brief i p)) ≤ M := by
  have a := ((diagonal_limit h v).mono_left e).const_mul (conj z * z)
  have d := (Complex.continuous_re.tendsto _).comp a
  refine ⟨(conj z * z * InfiniteBox.kernel l v.source v.source).re + 1,?_⟩
  filter_upwards [d.eventually_lt_const (lt_add_one _)] with i g p
  change (site l (brief i p) (z • evaluate v l (brief i p)) (z • evaluate v l (brief i p))).re ≤ _
  rw [site_smul,value_diagonal]
  exact g.le

include h e in
lemma reflected_bound (p : 0 < s) (c : Cutoff v s) :
    ∃ M : ℝ, ∀ᶠ i in (u : Filter Index), ∀ g : 0 < i.1,
      sq l (tr (ticks s i.2) (twin (evaluate v l (brief i g)))) ≤ M := by
  obtain ⟨M,d⟩ := bounded h e (doubled_test p c) (InfiniteBox.sign v.source.data)
  refine ⟨M,?_⟩
  filter_upwards [d] with i t g
  exact (congrArg (sq l) (double_entry p c l (brief i g))).trans_le (t g)

include b in
lemma reaches {z : Index → ℤ} {t : ℝ}
    (q : Tendsto (fun i => i.2.a * (z i:ℝ)) (u : Filter Index) (𝓝 t)) :
    ∀ᶠ i in (u : Filter Index), z i < i.1 * Bath.step i.2 := by
  filter_upwards [q.eventually_lt_const (lt_add_one _),
    b.duration.eventually (eventually_gt_atTop (t+1))] with i p y
  exact_mod_cast (mul_lt_mul_iff_right₀ i.2.pos).mp (p.trans y)

include b in
lemma quarter_date (z : Delay u) :
    ∀ᶠ i in (u : Filter Index), ∀ p : 0 < i.1, z.tick i + 1 ≤ quarter (brief i p) := by
  have k := (z.add z).limit.add (b.finer.mul_const 2)
  have d : Tendsto (fun i => i.2.a * ((z.tick i + z.tick i + 2 : ℤ):ℝ))
      (u : Filter Index) (𝓝 ((↑(z.add z).date : ℝ)+0*2)) := by
    simpa only [Int.cast_add,Int.cast_ofNat,mul_add,Delay.add] using k
  filter_upwards [reaches b d] with i t p
  have u₁ : length (brief i p) = i.1 * Bath.step i.2 := by
    rw [← Bath.width _ p]
    simp only [length,half,brief,Nat.cast_add,Nat.cast_one]
  unfold quarter
  omega

include h e b in
theorem frame (v : Local) :
    ∃ s : ℝ≥0, ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i in (u : Filter Index), ∀ p : 0 < i.1,
      Frame l (evaluate v l (brief i p)) (quarter (brief i p)) (ticks s i.2) M := by
  obtain ⟨s,r,c⟩ := Corridor.exists_cutoff v
  obtain ⟨K,k⟩ := bounded h e v 1
  obtain ⟨D,d⟩ := reflected_bound h e r c
  obtain ⟨E,y⟩ := reflected_bound (v:=v.offset (-1)) h e r c
  let M := max (max 1 K) (max D E)
  have t : 1 ≤ M := le_max_of_le_left (le_max_left _ _)
  refine ⟨s,M,t,?_⟩
  let z := Delay.basic e s
  filter_upwards [k,d,y,quarter_date b z,z.positive r,
    (Bath.second.mono_left e).eventually (Corridor.positions c),
    b.beta_limit.eventually (eventually_ge_atTop 1)] with i j v₁ v₂ q a g hot p
  have u₁ := q p
  have a₁ : ticks s i.2 ≤ quarter (brief i p) := le_trans (by exact le_add_of_nonneg_right zero_le_one) u₁
  have f := j p
  rw [one_smul] at f
  exact guard hot (lt_of_lt_of_le a a₁) g a₁ t
    (f.trans (le_max_of_le_left (le_max_right _ _)))
    ((v₁ p).trans (le_max_of_le_right (le_max_left _ _)))
    ((v₂ p).trans (le_max_of_le_right (le_max_right _ _)))

end Rectangle
end Mixed

#print axioms Mixed.Rectangle.bounded
#print axioms Mixed.Rectangle.reflected_bound
#print axioms Mixed.Rectangle.reaches
#print axioms Mixed.Rectangle.quarter_date
#print axioms Mixed.Rectangle.frame

end YMCS.Torus.WilsonLoop.Time
