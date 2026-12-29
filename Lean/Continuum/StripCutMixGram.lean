import StripCutMixPolar
/-! An infinite positive semidefinite matrix is characterized by its finite complex quadratic forms. This also checks Hermitian symmetry. -/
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

open Matrix
open scoped ComplexOrder MatrixOrder
abbrev Table := ℕ → ℕ → ℂ

def positive (Z : Table) := ∀ (D : Finset ℕ) (c : ℕ → ℂ), 0 ≤ form D c Z

lemma form_adj (Z : Table) (D : Finset ℕ) (c : ℕ → ℂ) :
    form D c (fun i j => conj (Z j i)) = conj (form D c Z) := by
  rw [form,Finset.sum_comm]
  simp only [form,map_sum,map_mul,starRingEnd_self_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem form_ext {U V : Table}
    (a : ∀ (D : Finset ℕ) (c : ℕ → ℂ), form D c U = form D c V) : U = V := by
  funext i j
  have b := polar U i j
  simp_rw [a] at b
  exact b.symm.trans (polar V i j)

lemma positive.hermitian (p : positive Z) : (Matrix.of Z).IsHermitian := by
  have a : (fun i j => conj (Z j i)) = Z := by
    apply form_ext
    intro D c
    rw [form_adj]
    exact IsSelfAdjoint.of_nonneg (p D c)
  exact congrArg Matrix.of a

theorem positive.gram (p : positive Z) : (Matrix.of Z).PosSemidef := by
  refine ⟨p.hermitian,fun x => ?_⟩
  convert p x.support x using 1
  unfold Finsupp.sum form
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change conj (x i) * Z i j * x j = _
  ring

lemma positive.closed {B : ℕ → Table} (h : ∀ᶠ n in atTop, positive (B n))
    (e : ∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 (Z i j))) : positive Z :=
  fun D c => ge_of_tendsto (form_limit D c e) (h.mono fun _ w => w D c)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
