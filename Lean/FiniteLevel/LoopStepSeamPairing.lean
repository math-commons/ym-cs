import LoopStepSeamRank
/-!
# The top perimeter controls each finite linear combination of spatial readings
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

variable {m : ℝ}

omit [Fintype I] in
theorem rescaled (h : Contact f r g C K)
    (p : ∀ᶠ i in f, 0 < r i) (t : Tendsto r f (𝓝 0))
    (b : ∀ i, g i ≤ m) (i j : I) :
    Tendsto (fun a => ((r a^(m+m):ℝ):ℂ) * K a i j) f
      (𝓝 (if i=j then if g i=m then (C i:ℂ) else 0 else 0)) := by
  have k := h i j
  simp only [matrix,of_apply] at k
  by_cases v : g i + g j = m + m
  · rw [v] at k
    by_cases e : i=j
    · subst j
      simpa [show g i=m by linarith] using k
    simpa [e] using k
  have q := thin p t k (b:=m+m) (lt_of_le_of_ne (add_le_add (b i) (b j)) v)
  by_cases e : i=j
  · subst j
    simpa [show g i≠m by intro e; exact v (by rw [e])] using q
  simpa [e] using q

def pairing (c : I → ℂ) (K : Matrix I I ℂ) := ∑ i, ∑ j, conj (c i)*c j*K i j

def top (c : I → ℂ) (g C : I → ℝ) (m : ℝ) :=
    ∑ i, if g i=m then ‖c i‖^2*C i else 0

theorem dominant (h : Contact f r g C K)
    (p : ∀ᶠ i in f, 0 < r i) (t : Tendsto r f (𝓝 0))
    (b : ∀ i, g i ≤ m) (c : I → ℂ) :
    Tendsto (fun a => ((r a^(m+m):ℝ):ℂ) * pairing c (K a)) f
      (𝓝 (top c g C m : ℂ)) := by
  have u := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
    (fun j _ => (rescaled h p t b i j).const_mul (conj (c i)*c j)))
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,mem_univ,if_true,Complex.conj_mul'] at u
  simp only [pairing,top,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_zero,Finset.mul_sum]
  refine u.congr' (Eventually.of_forall fun a => ?_)
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [mul_left_comm]

end Sewing

end Step

#print axioms Step.Sewing.rescaled
#print axioms Step.Sewing.dominant

end YMCS.Torus.WilsonLoop.Time
