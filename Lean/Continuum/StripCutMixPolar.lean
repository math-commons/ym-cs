import StripCutMixForm
/-! Four evaluations recover every complex entry. No prior Hermitian symmetry or equality of the two indices is required. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open scoped ComplexConjugate Classical
variable {k : ℤ} {D : Finset ℕ} {z₁ z₂ : ℕ → ℂ} {P Q : MatrixEntries} {Z : ℕ → ℕ → ℂ}

def plus (i j : ℕ) (a : ℂ) (n : ℕ) :=
  (if n = i then (1:ℂ) else 0) + if n = j then a else 0

lemma row_plus (i j : ℕ) (a : ℂ) (h : ℕ → ℂ) :
    ∑ r ∈ ({i,j} : Finset ℕ), plus i j a r * h r = h i + a*h j := by
  simp only [plus,add_mul,sum_add_distrib,ite_mul,zero_mul,one_mul]
  simp

lemma adjoint_plus (i j : ℕ) (a : ℂ) (h : ℕ → ℂ) :
    ∑ r ∈ ({i,j} : Finset ℕ), conj (plus i j a r) * h r = h i + conj a*h j := by
  simp only [plus,map_add,apply_ite (starRingEnd ℂ),map_one,map_zero,add_mul,
    sum_add_distrib,ite_mul,zero_mul,one_mul]
  simp

lemma form_plus (Z : ℕ → ℕ → ℂ) (i j : ℕ) (a : ℂ) :
    form {i,j} (plus i j a) Z = Z i i + a * Z i j + conj a * (Z j i + a * Z j j) := by
  simp only [form,mul_assoc,← Finset.mul_sum]
  rw [adjoint_plus]
  simp only [row_plus]

def extract (f : ℂ → ℂ) :=
  (f 1 - f (-1) - Complex.I * (f Complex.I - f (-Complex.I))) / 4

theorem polar (Z : ℕ → ℕ → ℂ) (i j : ℕ) :
    extract (fun a => form {i,j} (plus i j a) Z) = Z i j := by
  simp only [extract,form_plus,map_one,map_neg,Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

def recover (f : Finset ℕ → (ℕ → ℂ) → ℝ) (i j : ℕ) :=
  extract fun a => (f {i,j} (plus i j a) : ℂ)

theorem recover_limit {A : ℕ → ℕ → ℕ → ℂ} {f : Finset ℕ → (ℕ → ℂ) → ℝ}
    (h : ∀ i j (a : ℂ), Tendsto (fun n => form {i,j} (plus i j a) (A n)) atTop
      (𝓝 (f {i,j} (plus i j a) : ℂ))) (i j : ℕ) :
    Tendsto (fun n => A n i j) atTop (𝓝 (recover f i j)) := by
  have v := h i j
  have l := (((v 1).sub (v (-1))).sub
    (((v Complex.I).sub (v (-Complex.I))).const_mul Complex.I)).div_const 4
  exact l.congr' (.of_forall fun n => polar (A n) i j)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
