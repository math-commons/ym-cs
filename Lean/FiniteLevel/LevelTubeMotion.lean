import LevelTubeModulus
/-!
# Perturbed stationary contraction after a change of frame
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}

def Inside (h q : ℝ) : Prop :=
  ∀ {M : Shape} {v : Space M}, ‖v‖ ≤ h → Small q (lift v)

lemma inside (hq : 0 < q) : ∃ h, 0 < h ∧ Inside h q := by
  obtain ⟨p,i,j⟩ := to_link hq
  exact ⟨p/2,half_pos i,fun {_ _} e => j (e.trans_lt (half_lt_self i))⟩

theorem motion (g : Stable q) (a : Inside h q) (he : 0 < ε) :
    ∃ u, 0 < u ∧ ∀ {l : ℕ+} {M : Shape} {t : ℝ} {U : Field (fine l M)},
      t ≤ h → Contract l M t U →
      ∀ {Y : Space2 l M}, Box u Y →
        displace l M U Y.ofLp ∈ tube (fine l M) (t/2+ε) := by
  obtain ⟨η,z,j⟩ := g ε he
  obtain ⟨b,c,k⟩ := small_motion z
  refine ⟨b,c,?_⟩
  rintro l M t U m ⟨w,f,v,_,e⟩ Y y
  let T := displace l M U Y.ofLp
  have q' : Small q (rotate f U) := e ▸
    a (v.trans (show t/2 ≤ h by linarith [norm_nonneg w]))
  have s : ∀ i, op.d (rotate f T i) (rotate f U i) < η := by
    intro i
    rw [frame_d]
    unfold T displace
    split
    next => rwa [op.zero]
    next u =>
      simpa only [one_mul] using
        (show op.d (Colour.move (Y ⟨i,u⟩) * U i) (1*U i) < η by
          rw [op.right]; exact k _ (y _))
  obtain ⟨u,o⟩ := j q' s
  rw [← e,inverse_coords] at u
  refine ⟨f,coord (rotate f T),?_,o⟩
  exact (norm_le_norm_sub_add _ w).trans
    ((add_le_add u.le v).trans_eq (add_comm _ _))

#print axioms motion

end YMCS.Level.PureGuard
