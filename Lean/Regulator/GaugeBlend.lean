import GaugePalette
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

lemma small_last {m : Block} (g : SU) (q : δ ≤ ‖m‖) (a : 0 ≤ s)
    (b : s < δ/2) : δ/2 ≤ ‖m + s • g.val‖ := by
  have k := norm_sub_norm_le m (m + s • g.val)
  rw [sub_add_cancel_left,norm_neg,norm_smul,compact_unit,mul_one,Real.norm_eq_abs,
    abs_of_nonneg a] at k
  linarith

/-- Uniform separation for up to four colours. The two constants
are chosen before either the number of patches or the atlas. -/
theorem blend (n : k ≤ 4) : ∃ δ s : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < s ∧ Patch k δ s := by
  induction k with
  | zero => exact ⟨1,1,one_pos,le_rfl,one_pos,patch_zero⟩
  | succ k ih =>
    obtain ⟨δ,r,d,u,v,w⟩ := ih (by omega)
    obtain ⟨ε,e,y⟩ := separated (Fin k → Code) (show k < 4 by omega) (half_pos d)
    refine ⟨min (δ/2) (ε/2),min r (ε/8),by positivity,
      (min_le_left _ _).trans (by linarith),by positivity,?_⟩
    intro X B A t
    obtain ⟨G,f⟩ := w A (fun m i h j x => by
      obtain ⟨c,l,g⟩ := t m i h (by omega) x
      exact ⟨c,l,g.trans (min_le_left _ _)⟩)
    choose g p using fun o => y (A.model G o)
    refine ⟨Fin.snoc G g,fun x a ha => ?_⟩
    rw [append_turn]
    by_cases z : a (Fin.last k) < δ/2
    · exact (min_le_left _ _).trans (small_last _ (f x _ (drop_last ha (by linarith)))
        (ha.1 _).1 z)
    obtain ⟨c,fit⟩ := A.fit t G x
    have b := p (A.home k x) c (fun i => a i.castSucc) _ (fun i => ha.1 _)
      ⟨le_of_not_gt z,(ha.1 _).2⟩
    have l : (k:ℝ) * min r (ε/8) ≤ 4*(ε/8) :=
      mul_le_mul (by exact_mod_cast (show k ≤ 4 by omega)) (min_le_right _ _)
        (by positivity) (by norm_num)
    exact (min_le_right _ _).trans
      (le_trans (by linarith only [l]) (large_last (fun i => ha.1 _) fit b))

end
end YMCS.Torus.GaugeCover
