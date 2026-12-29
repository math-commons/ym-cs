import PhysicalRows
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PhysicalRows
open CountableRows Vertices
noncomputable section

variable {ι α E : Type} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
  [MeasurableSpace E] {P Q : Parameters} {V : Input ι α E ℂ} {src : α → Bool} {q : ℝ}

def realPart : ℂ →ₗ[ℝ] ℂ :=
  Complex.ofRealCLM.toLinearMap.comp Complex.reCLM.toLinearMap

def pairPart : ℂ →ₗ[ℝ] ℂ := (2:ℝ) • realPart

lemma realPart_le (z : ℂ) : ‖realPart z‖ ≤ ‖z‖ := by
  change ‖(z.re:ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm z

lemma pairPart_le (z : ℂ) : ‖pairPart z‖ ≤ 2*‖z‖ := by
  rw [pairPart,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (realPart_le z) (by norm_num)

lemma pairPart_read (z : ℂ) : pairPart z = ((2*z.re:ℝ):ℂ) := by
  change (2:ℝ) • (z.re:ℂ) = _
  rw [Complex.real_smul,Complex.ofReal_mul]

def splitMap (L : ℂ →ₗ[ℝ] ℂ) (i : Bool) := if i then L else realPart

def common (V : Input ι α E ℂ) (P : Parameters) (src : α → Bool) (X : ι → E) : ℝ :=
  (SourceRows.part V P src false X).re

def changePart (V : Input ι α E ℂ) (P : Parameters) (src : α → Bool) (X : ι → E) :=
  SourceRows.part V P src true X

structure Data (V : Input ι α E ℂ) (P Q : Parameters) (src : α → Bool) (q : ℝ) : Prop where
  test : Setup P Q q
  bound : Row V P
  order : ∀ a, src a = true → 2 ≤ V.d a ∧ V.d a = V.p a

namespace Data
variable [Countable α] (d : Data V P Q src q)

def project (L : ℂ →ₗ[ℝ] ℂ) (k : ∀ z, ‖L z‖ ≤ 2*‖z‖)
    {F : (ι → E) → ℂ} (m : ∀ X, L (changePart V P src X) = F X) :
    SourceRows.Expansion ι E Q (common V P src) F q where
  α := α
  num := inferInstance
  V := alter V src (splitMap L)
  src := src
  good := by
    refine ⟨budget _ d.test d.bound ?_ src,d.order,d.test.large,d.test.cap,d.test.tiny,d.test.unit⟩
    intro i z
    cases i
    · exact (realPart_le z).trans (by linarith only [norm_nonneg z])
    · exact k z
  common X := mapped _ d.test d.bound src false X
  source X := (mapped _ d.test d.bound src true X).trans (m X)

def phys : SourceRows.Expansion ι E Q (common V P src) (changePart V P src) q :=
  d.project LinearMap.id (fun z => by simp; linarith [norm_nonneg z]) (fun _ => rfl)

def empty : SourceRows.Expansion ι E Q (common V P src) (fun _ => 0) q :=
  d.project 0 (fun z => by simp) (fun _ => rfl)

def doubled : SourceRows.Expansion ι E Q (common V P src)
    (fun X => ((2*(changePart V P src X).re:ℝ):ℂ)) q :=
  d.project pairPart pairPart_le (fun _ => pairPart_read _)

end Data

end
end YMCS.PhysicalRows
