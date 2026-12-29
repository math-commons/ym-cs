import CutTower
import CutExterior

/-!
# Recursive integrated estimates with local and coarse Poisson tests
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

/-- A proof tree with conditional laws at each level. Different branches
can use different finite generators and different numbers of channels. -/
inductive Estimate {I : Type} [Fintype I] :
    {ι : Type} → [Fintype ι] → (ι → ℝ) → FieldM ι I → ℝ → Prop where
  | solve {ι κ : Type} [Fintype ι] [Fintype κ] {p : ι → ℝ} {P u : FieldM ι I}
      {L : FieldM ι I → FieldM ι I} {G : FieldM ι I → κ → ℝ} {γ v : ℝ}
      (a : Green p L G) (e : L u = centered p P) (q : IntegratedBound p L G u γ)
      (j : 0 < γ) (c : energy G P ≤ γ * v) : Estimate p P v
  | split {ι κ : Type} [Fintype ι] [Fintype κ] {p : ι → ℝ} {P : FieldM ι I}
      {a : κ → ℝ} {q : κ → ι → ℝ} {d : κ → ℝ} {c v : ℝ}
      (s : Split p a q) (b : Estimate a (retain q P) c)
      (f : ∀ z, Estimate (q z) P (d z)) (t : c + ∑ z, a z * d z ≤ v) :
      Estimate p P v
  | correct {ι : Type} [Fintype ι] {p : ι → ℝ} {P Y : FieldM ι I} {v b : ℝ}
      (e : avg p Y = avg p P) (a : ∀ x, (Y x).IsHermitian)
      (f : Estimate p Y b)
      (t : (∑ x, p x * ((P x * P x).trace.re - (Y x * Y x).trace.re)) + b ≤ v) :
      Estimate p P v
  | direct {ι : Type} [Fintype ι] {p : ι → ℝ} {P : FieldM ι I} {v : ℝ}
      (z : ∑ x, p x * (P x * P x).trace.re ≤ (avg p P * avg p P).trace.re + v) :
      Estimate p P v

theorem Estimate.bound (a : Estimate p P v) (h : Law p) (b : ∀ x, (P x).IsHermitian) :
    fluct p P ≤ v := by
  induction a with
  | solve k e q j d =>
    exact (bochner h b k e q j).trans ((div_le_iff₀ j).mpr (d.trans_eq (mul_comm _ _)))
  | split s _ _ t ih ihf =>
    exact s.bound (ih s.coarse (fun z => avg_hermitian _ b)) (fun z => ihf z (s.fibre z) b) t
  | correct e a _ t ih =>
    have u := ih h a
    rw [matrix_variance h,e] at u
    rw [matrix_variance h]
    simp only [mul_sub,sum_sub_distrib] at t
    linarith only [t,u]
  | direct z =>
    rw [matrix_variance h]
    linarith only [z]

theorem Cover.integrated [DecidableEq I] (s : Cover p P F D c r) (a : Estimate p P v) :
    ((1-avg p P)*avg p F).trace.re ≤ bill p P D c v :=
  s.loss (a.bound s.law (fun x => (s.positive x).1))

variable {n : ℕ} {U A₀ D₀ : FieldM ι (Fin n)} {w Q : ℕ → ℝ} {K : ℝ}

theorem integrated_exterior (s : Cover p U A₀ D₀ c r) (o : Ordered p A₀ w)
    (a : Estimate p U v) (h : bill p U D₀ c v ≤ r.factorial*ε) (j : 0 ≤ ε)
    (t : ∀ i, 0 < i → i ≤ r+1 →
      |Q i| ≤ 1 ∧ |Q i - Exterior.power w (range n) i| ≤ K*i) :
    coefficient Q (r+1) ≤ ε + K*((r:ℝ)+1) :=
  s.moments o (a.bound s.law (fun x => (s.positive x).1)) h j t

#print axioms Estimate.bound
#print axioms Cover.integrated
#print axioms integrated_exterior

end YMCS.Five.Exterior.Slab.Integrated
