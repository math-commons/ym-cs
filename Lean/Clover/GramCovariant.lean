import GramLog
/-!
# Gauge invariance of each site logarithm on the real chart
-/
set_option autoImplicit false
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Gram
noncomputable section
variable {N : Shape}
open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}


lemma diagonal_star (g : Frames N) :
    (Torus.diagonal g)ᴴ = Torus.diagonal g⁻¹ := by
  ext ⟨x,c,s⟩ ⟨y,b,t⟩
  by_cases ex : x = y
  · subst y
    by_cases es : s = t
    · subst t
      simp only [Torus.diagonal,conjTranspose_apply,of_apply,if_true,Pi.inv_apply]
      rfl
    simp [Torus.diagonal,es,Ne.symm es]
  simp [Torus.diagonal,ex,Ne.symm ex]

lemma frame_star (g : Frames N) (D : Kernel N) : (framed g D)ᴴ = framed g Dᴴ := by
  rw [framed,conjTranspose_mul,conjTranspose_mul,diagonal_star,diagonal_star,
    inv_inv,← mul_assoc,framed]

lemma covariant (g : Frames N) (U : Field N) :
    defect (rotate g U) = framed g (defect U) := by
  have e : scaled (rotate g U) = framed g (scaled U) := by
    rw [scaled,dirac_rotated,framed,scaled,mul_smul_comm,smul_mul_assoc]
  rw [defect,e,frame_star,defect,framed_residual,framed_mul]

variable {C q : ℝ} (d : Allowed r ρ C q) {T : Input N J}
    (h : Fits p d.pos.le T 1)

include h in
theorem invariant {v w : Value (J →₀ ℕ)} {u z : Vacuum.Space N}
    (hv : RealPoint v) (hw : RealPoint w) (hu : Reads T v u) (hz : Reads T w z)
    (g : Frames N) (e : chart ρ z = rotate g (chart ρ u)) (x : Site N) :
    evaluate w (root (residual ρ T) x) = evaluate v (root (residual ρ T) x) := by
  have a := sum_at d h v x
  have b := sum_at d h w x
  have f : ev w (residual ρ T) = framed g (ev v (residual ρ T)) := by
    rw [read_change d.rad.le d.cap h hw hz,read_change d.rad.le d.cap h hv hu,e,covariant]
  simp only [f,← framed_pow,frame_trace] at b
  exact neg_injective (b.unique a)

#print axioms covariant
#print axioms invariant

end
end YMCS.Torus.WilsonFree.Gram
