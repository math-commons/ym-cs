import DeckPatch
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
variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)
  {A : Field (fine l M) → ℝ} {D : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
variable (P : Form (Slice.bare l M τ A V₀ U₀))
  (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))

  (diagonal : ∀ x, Q.op (a.diagonalMap l x) = a.diagonalMap l (P.op x))
  (perm : ∀ y, Q.op (exchange p y) = exchange p (Q.op y))

include diagonal in
theorem Double.diagonal_offset (t : ℝ) (x : Modes l M) :
    Slice.offset Q t (x ∘ a.slot) = a.diagonalMap l (Slice.offset P t x) := by
  rw [Slice.offset,Slice.offset,map_smul]
  exact congrArg (t • ·) (functions P.symm Q.symm (fun r => (Real.sqrt r)⁻¹)
    diagonal (WithLp.toLp 2 x))

include hp perm in
theorem Double.exchange_packet (G₀ : Field (fine l N) → ℝ) (t R : ℝ) (x : Modes l N)
    (h : G₀ ((a.finer l).roll (Comparison.displaced Q t x)) =
      G₀ (Comparison.displaced Q t x)) :
    physicalPacket Q G₀ t R (x ∘ flip p) = physicalPacket Q G₀ t R x := by
  have v : Slice.offset Q t (x ∘ flip p) = exchange p (Slice.offset Q t x) := by
    rw [Slice.offset,Slice.offset,map_smul]
    exact congrArg (t • ·) (functions Q.symm Q.symm (fun r => (Real.sqrt r)⁻¹)
      perm (WithLp.toLp 2 x))
  have w : Comparison.displaced Q t (x ∘ flip p) =
      (a.finer l).roll (Comparison.displaced Q t x) := by
    rw [Comparison.displaced,Comparison.displaced,v]
    simpa only [Double.roll_copy] using! a.roll_displace p hp
      ((a.finer l).copy U₀) (Slice.offset Q t x).ofLp
  unfold physicalPacket packet
  rw [show Slice.displace l N ((a.finer l).copy U₀)
    (Slice.offset Q t (x ∘ flip p)).ofLp = _ from w,h,v]
  exact congrArg (_ * ·) (a.factors_turn p hp (heat τ t)
    (Slice.offset Q t x).ofLp (cancelGaussian x))

include hp diagonal in
theorem Double.linear_price (h : Tall m M) {b : ℝ} (r : 0 ≤ b)
    (rows : ∀ i j,
      exp (b*dist (anchor l N i) (anchor l N j)) *
        ∑ c : Axis, |applyReal Q.symm Real.log (pulse j c) i c| ≤ C) :
    |log (LinearMap.det P.op) - log (LinearMap.det Q.op)/2| ≤
      Comparison.multiplicity l * Forest.count M * (C*exp (-(b*m))) := by
  rw [← log_formula P,← log_formula Q]
  apply a.trace_difference
  intro i
  have u := (other_slot a p hp (flip p i) i).mpr (.inr rfl)
  have d := a.far h i (flip p i) u.symm (Ne.symm (flip_other p i))
  rw [onAxis,onAxis,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e (c : Axis) :
      applyReal P.symm Real.log (pulse (a.slot i) c) (a.slot i) c -
      applyReal Q.symm Real.log (pulse i c) i c =
      applyReal Q.symm Real.log (pulse (flip p i) c) i c := by
    have w := functions P.symm Q.symm Real.log diagonal (pulse (a.slot i) c)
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
