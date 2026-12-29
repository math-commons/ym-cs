import LoopStepSeamPairing
/-!
# Strictly positive leading coefficient and eventual separation for each nonzero superposition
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

namespace Step
open Reference Vacuum.Forest

namespace Sewing
variable {α : Type*} {f : Filter α} {r : α → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
    {g C : I → ℝ} {K : α → Matrix I I ℂ}

variable {m : ℝ} {c : I → ℂ}

omit [DecidableEq I] in
lemma positive_top (b : ∀ i, 0 < C i) (a : ∃ i, g i=m ∧ c i ≠ 0) :
    0 < top c g C m := by
  obtain ⟨i,u,v⟩ := a
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · split
    · exact mul_nonneg (sq_nonneg _) (b j).le
    · exact le_rfl
  rw [if_pos u]
  exact mul_pos (pow_pos (norm_pos_iff.mpr v) _) (b i)

theorem nonvanishing (h : Contact f r g C K)
    (p : ∀ᶠ i in f, 0 < r i) (t : Tendsto r f (𝓝 0))
    (b : ∀ i, g i ≤ m) (w : ∀ i, 0 < C i)
    (a : ∃ i, g i=m ∧ c i ≠ 0) :
    ∀ᶠ u in f, 0 < (pairing c (K u)).re := by
  have v := (Complex.continuous_re.tendsto _).comp (dominant h p t b c)
  rw [Complex.ofReal_re] at v
  filter_upwards [v.eventually (Ioi_mem_nhds (positive_top w a)),p] with u k j
  change 0 < (↑(r u^(m+m):ℝ) * pairing c (K u)).re at k
  rw [Complex.re_ofReal_mul] at k
  exact pos_of_mul_pos_right k (Real.rpow_nonneg j.le _)

end Sewing

end Step

#print axioms Step.Sewing.positive_top
#print axioms Step.Sewing.nonvanishing

end YMCS.Torus.WilsonLoop.Time
