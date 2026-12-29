import CloverShellAdjoint
/-! Single-slot identity for arbitrary continuous product probes and complex marginals. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}

def moment (P F : Tiles 1 → ℂ) := ∫ W, P W * F W ∂white 1
def adjust (i : Fin n) (m : Tiles 1 → ℂ) (G : Fin n → Tiles 1 → ℂ)
    (j : Fin n) (V : Tiles 1) :=
  if j = i then G j V - moment m (G j) else G j V

lemma adjust_cont (i : Fin n) (m : Tiles 1 → ℂ) (a : ∀ j, Continuous (G j)) (j : Fin n) :
    Continuous (adjust i m G j) := by
  unfold adjust
  by_cases h : j = i
  · simp only [if_pos h]
    exact (a j).sub continuous_const
  simp only [if_neg h]
  exact a j

lemma test_adjust (i : Fin n) (m : Tiles 1 → ℂ) (G : Fin n → Tiles 1 → ℂ) (W : Tiles n) :
    test (adjust i m G) W = test G W - moment m (G i) * rest i G W := by
  have r : rest i (adjust i m G) W = rest i G W := by
    exact prod_congr rfl (fun j e => if_neg (mem_erase.mp e).1)
  rw [test_factor i,test_factor i G,r,adjust,if_pos rfl,sub_mul]

theorem slot_test (i : Fin n) (b : Continuous M₁) (h : Continuous P)
    (d : ∀ j, Continuous (G j)) :
    (∫ W, centerSlot i M₁ P W * test G W ∂white n) =
      ∫ W, P W * test (adjust i M₁ G) W ∂white n := by
  have a : Continuous (rest i G) :=
    continuous_finsetProd _ fun j _ => (d j).comp (restrict_cont j)
  simp only [test_adjust]
  refine center_test i b h (test_cont d) (continuous_const.mul a) ?_
  intro W
  simp only [test_put i,← mul_assoc,integral_mul_const,moment]

end YMCS.Marked.Shell
end
