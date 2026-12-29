import DepthAction
import SchurUnique

/-! An explicit minimizer on the actual tree. Making the scalar and
tree corrections explicit permits taking limits of the raw response. -/
set_option autoImplicit false
open Finset Filter
open scoped Classical ComplexConjugate Topology
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
variable {M : Shape} {l : ℕ+} {τ β : ℝ}

section
variable {X Y I J : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype J]
variable (G : Grid X Y I J)

def fitTree (u : TreeQuotient.Field X I) (ψ : Y → ℂ) :=
  u + grad G.d (G.correct u (ψ + G.leg u))

theorem fit_tree (u : TreeQuotient.Field X I) (ψ : Y → ℂ) :
    G.slice (fitTree G u ψ) ∧ curl G.d (fitTree G u ψ) = curl G.d u ∧
      G.full (fitTree G u ψ) = G.straight u + grad G.D ψ := by
  let φ := G.correct u (ψ+G.leg u)
  have e : φ ∘ G.corner = ψ + G.leg u := by
    funext y
    simp [φ,Grid.correct,G.root,G.anchor,path]
  refine ⟨?_,TreeQuotient.gauge _ _ _,?_⟩
  · intro x
    rw [fitTree,telescope,G.reach]
    simp [Grid.correct,G.root,G.anchor,path]
  rw [fitTree,G.shifted,e,G.detour]
  funext y i
  simp only [Pi.add_apply,Pi.sub_apply,grad]
  abel

end

def liftAt (l : ℕ+) (β τ : ℝ) (C : Cov (fine l M)) (a : Data M) : Angle (fine l M) :=
  let T := step l M τ C
  let U := inverse β (representative l C a (current T a))
  let ψ := fun x => inverse (β/l.val) (fun q _ => shift T a q) x 0
  fitTree (grid l M) U ψ

theorem lift_solves (hb : 0 < β) (ht : 0 < τ) {C : Cov (fine l M)}
    (hc : Positive C) (a : Data M) :
    (grid l M).slice (liftAt l β τ C a) ∧
      quadratic β τ C a (liftAt l β τ C a) = action (step l M τ C) a := by
  let T := step l M τ C
  let z := current T a
  have hz : Horizontal z := horizontal (pos_step ht hc) a
  let U := inverse β (representative l C a z)
  have hu : normalized β U = representative l C a z := normalized_inverse hb _
  have hbo : 0 < β / l.val := div_pos hb (Nat.cast_pos.mpr l.property)
  let ψ := fun x => inverse (β/l.val) (fun q _ => shift T a q) x 0
  have hψ (q : Mode M) (i : Axis) : normalized (β/l.val) (fun x _ => ψ x) q i = shift T a q :=
    congrFun (congrFun (normalized_inverse hbo (fun p _ => shift T a p)) q) 0
  let v := fitTree (grid l M) U ψ
  obtain ⟨hv,cv,pv⟩ := fit_tree (grid l M) U ψ
  refine ⟨hv,(equality ht hc β a v).mpr ⟨?_,?_⟩⟩
  · rw [same_faces hc β (show curl (Prediction.d _) v = curl (Prediction.d _) U from cv),hu]
    exact response hc a hz
  · funext q i
    rw [residual,show (grid l M).full v = _ from pv,add,Pi.add_apply,Pi.add_apply,normalized_aliases,hu]
    change (a q i - ((_ : ℂ) + normalized (β/l.val) (grad (Prediction.d M) ψ) q i)) /
      (τ:ℂ) = z q i
    rw [normalized_grad,hψ]
    change (a q i - ((_ : ℂ) + k q i * shift (step l M τ C) a q)) / (τ:ℂ) = _
    rw [predicted l hc ht a q i,sub_sub_cancel,mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr ht.ne')]

theorem is_lift (hb : 0 < β) (ht : 0 < τ) {C : Cov (fine l M)}
    (hc : Positive C) {a : Data M} {u : Angle (fine l M)} (s : (grid l M).slice u)
    (v : quadratic β τ C a u = action (step l M τ C) a) :
    u = liftAt l β τ C a :=
  unique hb ht hc s (lift_solves hb ht hc a).1 v (lift_solves hb ht hc a).2

end
end YMCS.Torus.Schur.Depth
