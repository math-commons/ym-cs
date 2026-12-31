import HessianConvolution
/-!
# Size and first differences after the vanishing Hessian moment
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson.Differences (extent extent_cost extent_zero)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

lemma real_double (i j : Axis) (x : Point m) :
    (doubleGreen i j x : ℂ) = delta [(i,false),(j,true)] square x := by
  rw [double_square]
  simp [delta,shift,sub_eq_add_neg]

lemma third (i j : Axis) (p : Move) :
    Decays greenCost 2 (diff1 p (doubleGreen (m:=m) i j)) := by
  intro x
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [diff1,Complex.ofReal_sub,real_double]
  exact green_decay (w:=[p,(i,false),(j,true)]) (q:=1) rfl (by decide) x

lemma fourth (i j : Axis) (p q : Move) :
    Decays greenCost 3 (diff1 q (diff1 p (doubleGreen (m:=m) i j))) := by
  intro x
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [diff1,Complex.ofReal_sub,real_double]
  exact green_decay (w:=[q,p,(i,false),(j,true)]) (q:=2) rfl (by decide) x

structure KernelBounds (C : ℝ) (f : Point m → ℝ) : Prop where
  size : Decays C 2 f
  grad : ∀ p, Decays C 3 (diff1 p f)

theorem combined_bounds {D : ℝ} (h : Moments4 D) (a c b d i j : Axis) :
    KernelBounds (D*greenCost) (combine (m:=m) (hess a c b d) (doubleGreen i j)) := by
  constructor
  · exact cancel_decay (hess_zero a c b d m) (h m a c b d) green_pos (by decide) (third i j)
  intro p
  rw [combine_diff]
  exact cancel_decay (hess_zero a c b d m) (h m a c b d) green_pos (by decide) (fourth i j p)

#print axioms combined_bounds

end YMCS.Torus.ParityClover.Grid.Cube
end
