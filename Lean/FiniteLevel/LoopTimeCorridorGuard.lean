import LoopTimeCorridorTwice
/-!
# Three pure clover norms imply the estimate for every Wilson tape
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

namespace Corridor
variable {i : Index} {f g : Obs i} {d k m q : ℤ}

variable {v : Local} {s : ℝ≥0} {M : ℝ}

lemma guard (h : Hot i) (a : 0 < quarter i)
    (p : Room (v.sites i.2) m) (r : m ≤ quarter i)
    (u : 1 ≤ M) (b : sq l (v.fn l i) ≤ M)
    (x : sq l (tr m (twin (v.fn l i))) ≤ M)
    (y : sq l (tr m (twin ((v.offset (-1)).fn l i))) ≤ M) :
    Frame l (v.fn l i) (quarter i) m M := by
  have n : quarter i + quarter i ≤ length i := by unfold quarter; omega
  have t : Small l (v.fn l i) m M :=
    ⟨fun _ j k => twin_safe l v.source.data (Z:=v.sites i.2)
      (fun h => by have := p h; omega) j k,x⟩
  refine ⟨h,a,n,r,fun d q e => p.forwards r q e l v.source.data,
    p.backwards r l v.source.data,u,b,t,?_⟩
  have w : quarter i + quarter i - length i = 0 ∨ quarter i + quarter i - length i = -1 := by
    unfold quarter; omega
  rcases w with w|w
  · rw [w,tr_zero]
    exact t
  rw [w]
  change Small l (tr (-1) (look l i v.source.data (v.sites i.2))) m M
  rw [look_tr]
  exact ⟨fun _ j k => twin_safe _ _ (p.offset_minus (-1) (by norm_num)) j k,y⟩

lemma site_smul (l : ℕ) (z : ℂ) (f : Obs i) :
    site l i (z • f) (z • f) = (conj z * z) * site l i f f := by
  unfold site
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg (expectation _ _) (funext fun U => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  ring

lemma bounded (h : Clovers l u) (v : Local) (z : ℂ) :
    ∃ M : ℝ, ∀ᶠ i in (u : Filter Index), sq l (z • v.fn l i) ≤ M := by
  have a := (Local.converge h (v.offset (-1)) v).const_mul (conj z * z)
  have b := (Complex.continuous_re.tendsto _).comp a
  refine ⟨(conj z * z * InfiniteBox.kernel l v.source v.source).re + 1,?_⟩
  filter_upwards [b.eventually_lt_const (lt_add_one _)] with i p
  change (site l i (z • v.fn l i) (z • v.fn l i)).re ≤ _
  rw [site_smul,site_clover]
  exact p.le

lemma pure (h : Clovers l u) (v : Local) :
    ∃ M : ℝ, ∀ᶠ i in (u : Filter Index), sq l (v.fn l i) ≤ M := by
  simpa only [one_smul] using bounded h v 1

lemma reflected_bound (h : Clovers l u) (r : 0 < s) (c : Cutoff v s) :
    ∃ M : ℝ, ∀ᶠ i in (u : Filter Index), sq l (tr (ticks s i.2) (twin (v.fn l i))) ≤ M := by
  simp_rw [fun i => double_entry r c l i]
  exact bounded h _ _

end Corridor
end Mixed

#print axioms Mixed.Corridor.guard
#print axioms Mixed.Corridor.site_smul
#print axioms Mixed.Corridor.bounded
#print axioms Mixed.Corridor.pure
#print axioms Mixed.Corridor.reflected_bound

end YMCS.Torus.WilsonLoop.Time
