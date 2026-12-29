import CutBochner

/-!
# Multiscale disintegration of the matrix fluctuation term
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

variable {κ : Type} [Fintype κ] {a : κ → ℝ} {q : κ → ι → ℝ}

structure Split (p : ι → ℝ) (a : κ → ℝ) (q : κ → ι → ℝ) : Prop where
  coarse : Law a
  fibre : ∀ z, Law (q z)
  mix : ∀ x, p x = ∑ z, a z * q z x

def retain (q : κ → ι → ℝ) (P : FieldM ι I) : FieldM κ I :=
  fun z => avg (q z) P

theorem Split.sum (s : Split p a q) (f : ι → ℝ) :
    ∑ x, p x * f x = ∑ z, a z * ∑ x, q z x * f x := by
  simp only [s.mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma Split.law (s : Split p a q) : Law p := by
  constructor
  · intro x
    rw [s.mix]
    exact sum_nonneg fun z _ => mul_nonneg (s.coarse.pos z) ((s.fibre z).pos x)
  simpa only [mul_one,fun z => (s.fibre z).total,s.coarse.total] using s.sum (fun _ => 1)

omit [Fintype I] in
lemma Split.average (s : Split p a q) (P : FieldM ι I) :
    avg a (retain q P) = avg p P := by
  ext i j : 1
  simp only [avg_eval,retain,s.mix,Complex.ofReal_sum,Complex.ofReal_mul,
    mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem Split.variance (s : Split p a q) (P : FieldM ι I) :
    fluct p P = fluct a (retain q P) + ∑ z, a z * fluct (q z) P := by
  rw [matrix_variance s.law,matrix_variance s.coarse,s.average,
      s.sum (fun x => (P x*P x).trace.re)]
  simp only [fun z => matrix_variance (s.fibre z) P,retain,mul_sub,sum_sub_distrib]
  ring

/-- Different conditional generators may have very different costs.
Their weighted sum enters the estimate. -/
theorem Split.bound (s : Split p a q) (b : fluct a (retain q P) ≤ c)
    {d : κ → ℝ} (f : ∀ z, fluct (q z) P ≤ d z)
    (u : c + ∑ z, a z * d z ≤ v) : fluct p P ≤ v := by
  rw [s.variance]
  exact le_trans (add_le_add b (sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (f z) (s.coarse.pos z))) u

omit [Fintype I] in
lemma Split.positive (s : Split p a q) (h : ∀ x, (P x).PosSemidef) :
    ∀ z, (retain q P z).PosSemidef := fun z => avg_psd (s.fibre z) h

#print axioms Split.sum
#print axioms Split.law
#print axioms Split.average
#print axioms Split.variance
#print axioms Split.bound
#print axioms Split.positive

end YMCS.Five.Exterior.Slab.Integrated
