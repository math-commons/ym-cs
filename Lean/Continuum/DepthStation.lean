import DepthCritical

/-! In the stationarity equation the unknown graph coefficient occurs
against the joint Hessian. In the value its contribution vanishes. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.Variation.Depth
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n p : ℕ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {J J' : ℕ → F → ℝ} {y y' : ℕ → E → F} {P : F →L[ℝ] G} {L : E →L[ℝ] G}
  (c : ∀ i, Critical (J i) (y i) P L) (c' : ∀ i, Critical (J' i) (y' i) P L)

include c c'

theorem force_joint (a : Below (n+2) J J') (b : Below n y y') (h : 2 ≤ n)
    (v : Fin n → E) {w : F} (e : P w = 0) :
    Joint (fun i => D₂ (J i) 0 (dAt n (y i) v) w)
      (fun i => D₂ (J' i) 0 (dAt n (y' i) v) w) := by
  have u : SmoothAtZero J := fun i => (c i).regular
  have u' : SmoothAtZero J' := fun i => (c' i).regular
  have k := a.fixed u u' w
  have r := rest_joint (smooth_slope u w) (fun i => (c i).smooth)
    (smooth_slope u' w) (fun i => (c' i).smooth) (fun i => (c i).base) (fun i => (c' i).base)
    (k.weaken (Nat.le_succ _)) b h v
  have j := (b.weaken h).derivative.base (by decide)
  have s : Joint (fun i => D₁ (y i) 0 ∘ v) (fun i => D₁ (y' i) 0 ∘ v) :=
    Joint.pi fun z => j.apply (Joint.const (v z))
  have m := k.eval (Nat.lt_succ_self _) s
  exact ((Joint.const 0).sub (r.add m)).congr (fun i => (force (c i) v e).symm)
    (fun i => (force (c' i) v e).symm)

theorem envelope_joint (a : Below (n+1) J J') (b : Below n y y') (h : 2 ≤ n)
    (v : Fin (n+1) → E) :
    Joint (fun i => outerRest (J i) (y i) v)
      (fun i => outerRest (J' i) (y' i) v) := by
  have u : SmoothAtZero J := fun i => (c i).regular
  have u' : SmoothAtZero J' := fun i => (c' i).regular
  have j := ((b.weaken h).derivative.base (by decide)).apply (Joint.const (v (Fin.last n)))
  have k := a.moving u u' j
  have r := rest_joint (fun i => at_fixed (u i) _) (fun i => (c i).smooth)
    (fun i => at_fixed (u' i) _) (fun i => (c' i).smooth) (fun i => (c i).base)
    (fun i => (c' i).base) k b h (Fin.init v)
  exact r.congr (fun i => (envelope (c i) h v).symm)
    (fun i => (envelope (c' i) h v).symm)

end YMCS.Variation.Depth
end
