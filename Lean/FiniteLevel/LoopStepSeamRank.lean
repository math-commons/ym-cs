import LoopStepSeamDominance
/-!
# Finite families of distinct contours have invertible short-time matrices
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

def matrix (r : α → ℝ) (g : I → ℝ) (K : α → Matrix I I ℂ) (a : α) : Matrix I I ℂ :=
  Matrix.of fun i j => ((r a^(g i + g j):ℝ):ℂ) * K a i j

def Contact (f : Filter α) (r : α → ℝ) (g C : I → ℝ) (K : α → Matrix I I ℂ) : Prop :=
  ∀ i j, Tendsto (fun a => matrix r g K a i j) f (𝓝 (if i=j then (C i:ℂ) else 0))

omit [Fintype I] in
lemma diagonal_limit (h : Contact f r g C K) :
    Tendsto (matrix r g K) f (𝓝 (Matrix.diagonal (fun i => (C i:ℂ)))) := by
  refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
  rw [diagonal_apply]
  exact h i j

theorem full_rank (h : Contact f r g C K) (p : ∀ i, 0 < C i) (t : ∀ᶠ a in f, 0 < r a) :
    ∀ᶠ a in f, (K a).det ≠ 0 := by
  have b := (continuous_id.matrix_det.tendsto _).comp (diagonal_limit h)
  have c : (Matrix.diagonal (fun i => (C i:ℂ))).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr (p i).ne')
  have u : ∀ᶠ a in f, (matrix r g K a).det ≠ 0 := b.eventually_ne c
  filter_upwards [u,t] with a q t
  let D := Matrix.diagonal (fun i => ((r a ^ g i : ℝ) : ℂ))
  have e : matrix r g K a = D * K a * D := by
    ext i j
    rw [matrix,of_apply,Real.rpow_add t,Complex.ofReal_mul]
    simp only [D,mul_diagonal,diagonal_mul]
    ring
  intro k
  rw [e,det_mul,det_mul,k,mul_zero,zero_mul] at q
  exact q rfl

end Sewing

end Step

#print axioms Step.Sewing.diagonal_limit
#print axioms Step.Sewing.full_rank

end YMCS.Torus.WilsonLoop.Time
