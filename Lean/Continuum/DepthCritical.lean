import DepthRemainder

/-! The stationary chain rule in arbitrary order. The possible highest
derivative of the graph in the frozen formula is vertical. -/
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

variable {J : F → ℝ} {y : E → F} {P : F →L[ℝ] G} {L : E →L[ℝ] G}

lemma free (c : Critical J y P L) (h : 2 ≤ n) (v : Fin n → E) :
    P (dAt n y v) = 0 := by
  have e : P (dAt n y v) = dAt n (P ∘ y) v :=
    (DFunLike.congr_fun (P.iteratedFDeriv_comp_left c.smooth (i := n) (by simp)) v).symm
  rw [e,c.proj]
  cases n with
  | zero => omega
  | succ n =>
    have r : D₁ (L : E → G) = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
    rw [iteratedFDeriv_succ_apply_right]
    change dAt n (D₁ (L : E → G)) (Fin.init v) _ = _
    rw [r]
    unfold dAt
    rw [iteratedFDeriv_const_of_ne (by omega : n ≠ 0)]
    rfl

lemma force (c : Critical J y P L) (v : Fin n → E) {w : F} (e : P w = 0) :
    D₂ J 0 (dAt n y v) w =
      0 - (rest (slope J w) y v + dAt n (slope J w) (D₁ y 0 ∘ v)) := by
  have t : slope J w ∘ y =ᶠ[𝓝 0] fun _ => 0 := c.stat.mono fun i k => k w e
  have h : D₁ (slope J w) 0 (dAt n y v) = D₂ J 0 (dAt n y v) w :=
    read₁ c.regular _ _
  unfold rest outerRest
  rw [h,d_agree t]
  unfold dAt
  rw [iteratedFDeriv_fun_zero]
  change _ = 0 - (0 - _ - _ + _)
  abel

lemma envelope (c : Critical J y P L) (h : 2 ≤ n) (v : Fin (n+1) → E) :
    outerRest J y v = rest (slope J (D₁ y 0 (v (Fin.last n)))) y (Fin.init v) := by
  let w := v (Fin.last n)
  have r : slope (J ∘ y) w =ᶠ[𝓝 0] slope J (D₁ y 0 w) ∘ y := c.frozen w
  have e : D₁ (slope J (D₁ y 0 w)) 0 (dAt n y (Fin.init v)) = 0 := by
    rw [show D₁ (slope J (D₁ y 0 w)) 0 (dAt n y (Fin.init v)) =
      D₂ J 0 (dAt n y (Fin.init v)) (D₁ y 0 w) from read₁ c.regular _ _,
      c.regular.isSymmSndFDerivAt_of_omega _ _,c.orthogonal w (free c h _)]
  unfold rest outerRest
  rw [d_next (c.unfolded.comp 0 c.smooth),d_agree r,d_next c.regular,e,sub_zero]
  rfl

end YMCS.Variation.Depth
end
