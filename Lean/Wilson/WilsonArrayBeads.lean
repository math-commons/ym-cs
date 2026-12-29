import WilsonArrayCentered
/-!
# Resolving the two signs of the energy at each finite eigenvalue
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}

open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ} (L : I → ℕ) (z : I → ℂ)
    (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))


def Atoms.left (A : Atoms n) : Atoms n where
  base := A.base
  mass i := if A.base i ≤ 1 then A.mass i else 0
  live := A.live
  pos i := by split; exact A.pos i; exact le_rfl

def Atoms.right (A : Atoms n) : Atoms n where
  base := A.base
  mass i := if A.base i ≤ 1 then 0 else A.mass i
  live := A.live
  pos i := by split; exact le_rfl; exact A.pos i

theorem bead_left (e : 0 ≤ x) (u : m < n) (h : x ≤ 1) :
    x^n * (bead n e).val ^ delta n m = x^(n+m) ∧
    x^n * (bead n e).val ^ (-delta n m) = x^(n-m) := by
  have p : x^n * (bead n e).val ^ delta n m = x^(n+m) := by
    rcases e.eq_or_lt with y|y
    · subst x
      rw [zero_pow (show n ≠ 0 by omega),zero_pow (show n+m ≠ 0 by omega),zero_mul]
    have v := h.trans (one_le_inv₀ y |>.mpr h)
    rw [bead_power,scale,if_neg y.ne',min_eq_left v,pow_add]
  have z := bead_pair e u
  rw [mul_add,p] at z
  exact ⟨p,add_left_cancel z⟩

theorem bead_right (e : 0 ≤ x) (u : m < n) (h : 1 < x) :
    x^n * (bead n e).val ^ (-delta n m) = x^(n+m) ∧
    x^n * (bead n e).val ^ delta n m = x^(n-m) := by
  have p : x^n * (bead n e).val ^ (-delta n m) = x^(n+m) := by
    have y := zero_lt_one.trans h
    have v := (inv_le_one_of_one_le₀ h.le).trans h.le
    rw [Real.rpow_neg (bead_pos _ _).le,bead_power,scale,if_neg y.ne',
      min_eq_right v,inv_pow,inv_inv,pow_add]
  have z := bead_pair e u
  rw [add_comm _ ((bead n e).val ^ (-delta n m)),mul_add,p] at z
  exact ⟨p,add_left_cancel z⟩

#print axioms Atoms.left
#print axioms Atoms.right
#print axioms bead_left
#print axioms bead_right
end YMCS.Torus.WilsonLoop.Profile.Quadrature
