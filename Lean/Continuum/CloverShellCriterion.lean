import CloverShellCost
/-! An exact fixed-space criterion for the original regulator with both tests on bounded functions independent of the mesh. -/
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
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}

def StepOne (k : ℤ) := ∀ L ∈ sizes, ∃ z,
  Tendsto (fun r => coordinate (diag 0) (firstLaw k r)) (approach thermalNode L) (𝓝 z)

def StepTwo (k : ℤ) := ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, ∃ z,
  Tendsto (fun o => packet p (nthLaw k o)) (approach fieldNode X) (𝓝 z)

theorem one_iff (k : ℤ) : FirstEstimate k ↔ StepOne k := by
  constructor
  · intro v L a
    obtain ⟨z,u⟩ := v L a
    refine ⟨(z:ℂ)/4,(u.ofReal.div_const 4).congr' ?_⟩
    filter_upwards [first_formula k a] with r e
    rw [e,mul_div_cancel_left₀ _ (by norm_num : (4:ℂ) ≠ 0)]
  intro v L a
  obtain ⟨z,u⟩ := v L a
  refine ⟨(4*z).re,(Complex.continuous_re.continuousAt.tendsto.comp
    (u.const_mul 4)).congr' ?_⟩
  filter_upwards [first_formula k a] with r e
  simp only [Function.comp_apply,← e,Complex.ofReal_re]

theorem two_iff (k : ℤ) : SeparatedProducts k ↔ StepTwo k := by
  constructor
  · intro v n m p X a
    obtain ⟨z,u⟩ := v n m p X a
    refine ⟨z/4^n,(u.div_const (4^n)).congr' ?_⟩
    filter_upwards [product_formula k p a] with o e
    rw [e,mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num : (4:ℂ) ≠ 0))]
  intro v n m p X a
  obtain ⟨z,u⟩ := v n m p X a
  exact ⟨4^n*z,(u.const_mul (4^n)).congr' ((product_formula k p a).mono fun _ e => e.symm)⟩

theorem fixed_space (k : ℤ) (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ StepOne k ∧ StepTwo k := by
  rw [clover_criterion k a b,one_iff,two_iff]

end YMCS.Marked.Shell
end
