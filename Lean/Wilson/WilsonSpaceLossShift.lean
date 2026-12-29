import WilsonSpaceLossFreq
/-!
# Uniform continuity suppresses high frequencies on every finite mesh
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


namespace Bump

variable (f : Bump)

theorem coeff_move (χ : AddChar (Plane.Base N) ℂ) (v : Plane.Base N) :
    ‖f.coeff χ‖ * phase χ v ≤ dist f.window (shifted (chart _ v) f.window) := by
  have e : (∑ y, sample N (shifted (chart _ v) f.window) y * χ (y+v)) = f.coeff χ := by
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
    intro y
    rw [sampled_shift,price_complex]
    rfl
  have d : f.coeff χ * (χ v - 1) =
      ∑ y, (sample N f.window y - sample N (shifted (chart _ v) f.window) y) * χ (y+v) := by
    simp only [sub_mul,sum_sub_distrib,e,mul_sub,mul_one]
    simp only [coeff,χ.map_add_eq_mul,price_complex,sum_mul,mul_assoc]
  rw [phase,← norm_mul,d]
  refine (norm_sum_le _ _).trans (le_trans ?_ (sample_lip N f.window _))
  apply sum_le_sum
  intro y _
  rw [norm_mul,χ.norm_apply,mul_one]

theorem local_shift {ε : ℝ} (e : 0 < ε) :
    ∃ V ∈ 𝓝 (0:Area), ∀ y ∈ V, dist f.window (shifted y f.window) < ε := by
  have a : Continuous (fun y => shifted y f.window) :=
    shifted_continuous.comp (continuous_id.prodMk (continuous_const (y:=f.window)))
  have h : ∀ᶠ y in 𝓝 (0:Area), dist f.window (shifted y f.window) < ε :=
    (continuous_const.dist a).continuousAt.eventually
      (gt_mem_nhds (by simpa [shifted_zero] using e))
  exact ⟨_,h,fun _ v => v⟩

#print axioms coeff_move
#print axioms local_shift
end Bump
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
