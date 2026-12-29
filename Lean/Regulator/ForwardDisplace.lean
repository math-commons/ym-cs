import ForwardProjection
import InnerAngularBall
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
open YMCS.TreeQuotient (segment rev)

/-- Small common chord radius for all relative logarithms. -/
def Chord (q ε : ℝ) :=
  ∀ g : SU, op.d g 1 < q → ∃ x : Colour.Triple, ‖x‖ ≤ ε ∧ Colour.move x = g

theorem chord_exists {ε : ℝ} (p : 0 < ε) : ∃ q, 0 < q ∧ Chord q ε := by
  obtain ⟨q,h,v⟩ := Angular.uniform_ball (by positivity : 0 < ε/3)
  refine ⟨q,h,?_⟩
  intro g y
  obtain ⟨e,m⟩ := v g (by rwa [← deq])
  refine ⟨WithLp.toLp 2 (Angular.angle g),?_,e⟩
  apply le_of_sq_le_sq _ p.le
  rw [EuclideanSpace.norm_sq_eq]
  have b (i : Axis) : ‖Angular.angle g i‖^2 ≤ (ε/3)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (m i).le _
  refine le_trans (b := ∑ _ : Axis, (ε/3)^2) (sum_le_sum (fun i _ => b i)) ?_
  rw [Fin.sum_univ_three]
  nlinarith

theorem Chord.displacements {q ε : ℝ} (p : Chord q ε)
    {U V : Field (fine l M)} (u : OnTree l M U) (v : OnTree l M V)
    (d : ∀ i, op.d (V i) (U i) < q) :
    ∃ Y : Space2 l M, (∀ i, ‖Y i‖ ≤ ε) ∧ displace l M U Y.ofLp = V := by
  have e (i : Free l M) : op.d (V i.val * (U i.val)⁻¹) 1 < q := by
    rw [← op.right (U i.val),mul_assoc,inv_mul_cancel,mul_one,one_mul]
    exact d _
  choose X h t using fun i : Free l M => p _ (e i)
  refine ⟨WithLp.toLp 2 X,h,?_⟩
  funext i
  rw [displace]
  split
  next b => rw [show U i = 1 from tree_iff.mp u ⟨i,b⟩,show V i = 1 from tree_iff.mp v ⟨i,b⟩]
  next b =>
    change Colour.move (X ⟨i,b⟩) * U i = _
    rw [t]
    exact inv_mul_cancel_right _ _

end
end YMCS.Torus.Vacuum.Forest
