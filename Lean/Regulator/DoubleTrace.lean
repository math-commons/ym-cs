import DoublePulse
import DoubleOffset
import DoublePositive
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

def onAxis (T : Space2 l M →ₗ[ℝ] Space2 l M) (i : Slice.Free l M) : ℝ :=
  ∑ c : Axis, T (pulse i c) i c

def axisTrace (T : Space2 l M →ₗ[ℝ] Space2 l M) : ℝ := ∑ i, onAxis T i

theorem Double.trace_difference (a : Double M N)
    (T : Space2 l M →ₗ[ℝ] Space2 l M) (R : Space2 l N →ₗ[ℝ] Space2 l N)
    (same : ∀ i, |onAxis T (a.slot i) - onAxis R i| ≤ ε) :
    |axisTrace T - axisTrace R/2| ≤ Comparison.multiplicity l * Forest.count M * ε := by
  obtain ⟨p,hp⟩ := a.modes l
  have z : ∑ i, onAxis T (a.slot i) = 2*axisTrace T := by
    simp only [← hp]
    rw [Equiv.sum_comp p (fun j => onAxis T j.1),Fintype.sum_prod_type]
    simp [axisTrace,two_mul,sum_add_distrib]
  have w := (abs_sum_le_sum_abs (fun i => onAxis T (a.slot i) - onAxis R i) univ).trans
    (sum_le_sum (s := univ) (fun i _ => same i))
  rw [sum_sub_distrib,z,show (∑ i, onAxis R i) = axisTrace R from rfl,
    show 2 * axisTrace T - axisTrace R = 2*(axisTrace T-axisTrace R/2) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_congr p,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    Comparison.count] at w
  unfold Forest.count
  linarith only [w]

variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)
  {A : Field (fine l M) → ℝ} {D : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (inc : ∀ᶠ x in 𝓝 (0 : Space2 l M),
      D ((a.finer l).copy (Slice.displace l M U₀ x.ofLp)) =
        2*A (Slice.displace l M U₀ x.ofLp))
  (deck : ∀ᶠ y in 𝓝 (0 : Space2 l N),
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) (exchange p y) =
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) y)

variable (P : Form (Slice.bare l M τ A V₀ U₀))
  (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))


include hp inc deck in
/-- On a double only the other copy appears in the trace error.
Choose φ = Real.log or a logarithm divided by two for the Jacobian. -/
theorem Double.image_trace (φ : ℝ → ℝ) (h : Tall m M) {b : ℝ} (r : 0 ≤ b)
    (rows : ∀ i j,
      exp (b*dist (anchor l N i) (anchor l N j)) *
        ∑ c : Axis, |applyReal Q.symm φ (pulse j c) i c| ≤ C) :
    |axisTrace (applyReal P.symm φ) - axisTrace (applyReal Q.symm φ)/2| ≤
      Comparison.multiplicity l * Forest.count M * (C*exp (-(b*m))) := by
  apply a.trace_difference
  intro i
  have u := (other_slot a p hp (flip p i) i).mpr (.inr rfl)
  have d := a.far h i (flip p i) u.symm (Ne.symm (flip_other p i))
  rw [onAxis,onAxis,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e (c : Axis) :
      applyReal P.symm φ (pulse (a.slot i) c) (a.slot i) c -
      applyReal Q.symm φ (pulse i c) i c =
      applyReal Q.symm φ (pulse (flip p i) c) i c := by
    have w := a.functional p hp inc deck P Q φ (pulse (a.slot i) c)
    rw [a.pulse_pair p hp,map_add] at w
    have q := congrArg (fun y : Space2 l N => y i c) w
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact q.symm)
  simp only [e]
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left d r))
    (sum_nonneg fun _ _ => abs_nonneg _)) (rows i (flip p i))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
