import PhysicalDisks
/-!
# The volume-weighted analytic difference for two arbitrary shapes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

def contrastAt (N M : Shape) (k : ℤ) (β : ℝ) (z : ℂ) :=
  (fraction M N:ℂ) * Micro.jump N k β z - (fraction N M:ℂ) * Micro.jump M k β z

lemma size_le (M : Shape) (a : 0 < β) (N : Shape) (c : ℝ) :
    diskSize N M β c ≤ widthAt N β c :=
  mul_le_of_le_one_left (width_pos _ a _).le (frac_le _ _)

lemma weighted_bound (u : ready N β) (p : Prices 1 D) (k : ℤ)
    (a : ‖z‖ ≤ widthAt N β (Mirror.fee k D)) (M : Shape) :
    ‖(fraction M N:ℂ)*Micro.jump N k β z‖ ≤ 1/2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (frac_pos _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (frac_le _ _)).trans (half_bound u p k a)

theorem control (u : ready N β) (v : ready M β) (p : Prices 1 D) (k : ℤ) :
    Micro.Disk (contrastAt N M k β) (diskSize N M β (Mirror.fee k D)) := by
  have x : 0 < β := by linarith only [u.2.1]
  let c := Mirror.fee k D
  have g := size_le M x N c
  have y : diskSize N M β c ≤ widthAt M β c := by rw [symmetric]; exact size_le _ x _ _
  refine ⟨disk_pos _ _ x _,fun z t =>
    (((regular u p k).smooth _ (t.trans g)).const_mul (fraction M N:ℂ)).sub
      (((regular v p k).smooth _ (t.trans y)).const_mul (fraction N M:ℂ)),fun z t => ?_⟩
  rw [contrastAt]
  refine (norm_sub_le _ _).trans ?_
  linarith only [weighted_bound u p k (t.trans g) M,weighted_bound v p k (t.trans y) N]

lemma real_shift (N M : Shape) (k : ℤ) (u : 0 < β) (v : 0 < changed N M β c t) :
    contrastAt N M k β ((diskSize N M β c:ℂ) * ↑(-t)) =
      ↑(balance N M k (changed N M β c t) - balance N M k β) := by
  have h : β - diskSize N M β c * -t = changed N M β c t := by unfold changed; ring
  rw [contrastAt,← Complex.ofReal_mul,Micro.jump,Micro.jump,
    real_change _ k u.le (v.le.trans_eq h.symm),real_change _ k u.le (v.le.trans_eq h.symm),h]
  unfold balance value
  push_cast
  ring

#print axioms weighted_bound
#print axioms control
#print axioms real_shift

end Physical

end YMCS.Marked.FiniteLevel.Flow
