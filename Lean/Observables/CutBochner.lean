import CutVariance

/-!
# Integrated Bochner comparison in the directions of a cut observable
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
open Strip.Cutoff
variable {ι I : Type} [Fintype ι] [Fintype I]
  {p : ι → ℝ} {P F D : ι → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {c v ε : ℝ} {r : ℕ}

abbrev FieldM (ι I : Type) := ι → Matrix I I ℂ

def pairing (p : ι → ℝ) (F D : FieldM ι I) :=
  ∑ x, p x * ((F x)ᴴ * D x).trace.re

def centered (p : ι → ℝ) (P : FieldM ι I) : FieldM ι I :=
  fun x => P x - avg p P

omit [Fintype I] in
lemma avg_hermitian (p : ι → ℝ) (b : ∀ x, (P x).IsHermitian) :
    (avg p P).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [avg,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,fun x => (b x).eq]

lemma centered_square (p : ι → ℝ) (b : ∀ x, (P x).IsHermitian) :
    pairing p (centered p P) (centered p P) = fluct p P := by
  refine sum_congr rfl fun x _ => ?_
  unfold centered
  rw [((b x).sub (avg_hermitian p b)).eq]

lemma pairing_centered (h : Law p) (b : ∀ x, (P x).IsHermitian) :
    pairing p P (centered p P) = fluct p P := by
  rw [matrix_variance h]
  simp only [pairing,centered,fun x => (b x).eq,trace_sub,Complex.sub_re,
    mul_sub,sum_sub_distrib,← tr_avg_mul]

lemma pairing_nn (h : Law p) (F : FieldM ι I) : 0 ≤ pairing p F F :=
  sum_nonneg fun i _ => mul_nonneg (h.pos i) (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self _).trace_nonneg).1

lemma fluct_nn (h : Law p) (b : ∀ x, (P x).IsHermitian) : 0 ≤ fluct p P :=
  (centered_square p b) ▸ pairing_nn h (centered p P)

/- Real gradient channels include square roots of their weights.
One may split complex matrix entries into real and imaginary parts. -/
variable {κ : Type} [Fintype κ] {L : FieldM ι I → FieldM ι I}
    {G : FieldM ι I → κ → ℝ} {u : FieldM ι I} {γ : ℝ}

def energy (G : FieldM ι I → κ → ℝ) (P : FieldM ι I) := ∑ j, G P j ^ 2

def Green (p : ι → ℝ) (L : FieldM ι I → FieldM ι I) (G : FieldM ι I → κ → ℝ) :=
  ∀ f g, pairing p f (L g) = ∑ i, G f i * G g i

def IntegratedBound (p : ι → ℝ) (L : FieldM ι I → FieldM ι I)
    (G : FieldM ι I → κ → ℝ) (u : FieldM ι I) (γ : ℝ) :=
  γ * energy G u ≤ pairing p (L u) (L u)

lemma green_cs (a : Green p L G) (f g : FieldM ι I) :
    (pairing p f (L g))^2 ≤ energy G f * energy G g := by
  rw [a]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

/-- A single matrix-valued Poisson solution suffices. No lower bound
on curvature at an individual cut is used. -/
theorem bochner (h : Law p) (b : ∀ x, (P x).IsHermitian)
    (a : Green p L G) (e : L u = centered p P)
    (q : IntegratedBound p L G u γ) (j : 0 < γ) :
    fluct p P ≤ energy G P / γ := by
  have c := green_cs a P u
  rw [e,pairing_centered h b] at c
  unfold IntegratedBound at q
  rw [e,centered_square p b] at q
  rw [le_div_iff₀ j]
  have y : 0 ≤ energy G P := sum_nonneg fun _ _ => sq_nonneg _
  rcases (fluct_nn h b).eq_or_lt with k|k
  · rw [← k,zero_mul];exact y
  apply le_of_mul_le_mul_right _ k
  linarith only [mul_le_mul_of_nonneg_left c j.le,mul_le_mul_of_nonneg_left q y]

#print axioms avg_hermitian
#print axioms centered_square
#print axioms pairing_centered
#print axioms pairing_nn
#print axioms fluct_nn
#print axioms green_cs
#print axioms bochner

end YMCS.Five.Exterior.Slab.Integrated
