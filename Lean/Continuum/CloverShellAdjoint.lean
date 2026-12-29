import CloverShellCenter
/-! Inserting a centered test at one specified mark is exactly dual to removing its marginal from the density. -/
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

lemma center_test (i : Fin n) (b : Continuous M₁) (h : Continuous P) (d : Continuous Q)
    {G : Tiles n → ℂ} (a : Continuous G)
    (v : ∀ W, (∫ V, M₁ V * Q (put i W V) ∂white 1) = G W) :
    (∫ W, centerSlot i M₁ P W * Q W ∂white n) = ∫ W, P W * (Q W - G W) ∂white n := by
  have t : Continuous (fun W => M₁ (restrictOne i W) * eraseLaw i P W) :=
    (b.comp (restrict_cont i)).mul (erase_cont i h)
  simp only [centerSlot,sub_mul,mul_sub]
  have u : Integrable (fun W => P W * Q W) (white n) := white_int (h.mul d)
  have r : Integrable (fun W => M₁ (restrictOne i W) * eraseLaw i P W * Q W) (white n) :=
    white_int (t.mul d)
  have s : Integrable (fun W => P W * G W) (white n) := white_int (h.mul a)
  rw [integral_sub u r,erase_test i b h d,integral_sub u s]
  simp only [v]

def test (F : Fin n → Tiles 1 → ℂ) (W : Tiles n) :=
  ∏ i, F i (restrictOne i W)

lemma test_cont {F : Fin n → Tiles 1 → ℂ} (h : ∀ i, Continuous (F i)) :
    Continuous (test F) :=
  continuous_finsetProd _ fun i _ => (h i).comp (restrict_cont i)

def rest (i : Fin n) (F : Fin n → Tiles 1 → ℂ) (W : Tiles n) :=
  ∏ j ∈ univ.erase i, F j (restrictOne j W)

lemma test_factor (i : Fin n) (F : Fin n → Tiles 1 → ℂ) (W : Tiles n) :
    test F W = F i (restrictOne i W) * rest i F W :=
  (mul_prod_erase _ _ (mem_univ i)).symm

lemma test_put (i : Fin n) (F : Fin n → Tiles 1 → ℂ) (W : Tiles n) (V : Tiles 1) :
    test F (put i W V) = F i V * rest i F W := by
  rw [test_factor i,put_same]
  exact congrArg (F i V * ·) (prod_congr rfl (fun j e =>
    congrArg (F j) (put_other (mem_erase.mp e).1 W V)))

end YMCS.Marked.Shell
end
