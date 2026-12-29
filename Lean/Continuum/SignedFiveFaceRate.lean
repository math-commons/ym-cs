import SignedFiveUncut
/-! A physical one-face insertion, uniform on all aligned meshes and across all seams. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}

theorem face_rate (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M : Shape, q.sides = Cells.fine l M →
      ∀ (x : Site M) (i : Axis) (a : Label),
        ‖outgoing (beta 1 q.a) k (cooling l q/τ)
          (Forest.badFace (MarkFlow.radius (cooling l q)) (x,i))
          (Q q.a (beta 1 q.a) k q.ref a (Cells.start l x))‖ ≤ 24*q.a^(j+1) := by
  filter_upwards [outgoing_rate k h l p (j+4),center_max k L,wide_eventually h]
    with q v d w M e x i a
  have g := face_alarm x i (MarkFlow.radius (cooling l q))
  rw [e] at w
  exact (v M e).physical g.1 g.2 w a (d a)
    ((central (reachFace l) (Cells.start l x)).weaken (show 3 ≤ reachFace l by
      change 3 ≤ l.val + (14*l.val+2)
      have b : 1 ≤ l.val := l.property
      omega))

lemma outgoing_size (L : Period) (l : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ M : Shape, q.sides = Cells.fine l M →
        Fintype.card (Site M × Axis) * q.a^3 ≤ C := by
  let V := |MarkFlow.boxRatio L| + 1
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  have y : MarkFlow.boxRatio L < V := by unfold V; linarith [le_abs_self (MarkFlow.boxRatio L)]
  refine ⟨3*V*(4/(l.val:ℝ))^3,by unfold V; positivity,?_⟩
  filter_upwards [(MarkFlow.ratio_limit x).eventually (gt_mem_nhds y)] with q d M e
  have g := volume_down q e d.le
  rw [Forest.count_link]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 3))
    (pow_pos q.pos 3).le).trans_eq ?_
  have := q.pos
  rw [cooling,beta,mul_one]
  field_simp

end YMCS.Marked.Shell.LocalPhase
end
