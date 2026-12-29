import SignedFiveBetaQuotient
/-! The total energy is a sum of bounded translated real insertions. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}

def siteEnergy (x : Site N) (U : Field N) : ℂ := (pointCost U x:ℂ)/6

lemma site_limit (U : Field N) (x : Site N) : pointCost U x ≤ 6 := by
  refine (sum_le_sum (s:=univ) (f:=fun j => loss (face U x (j+1) (j+2))) (g:=fun _ => (2:ℝ))
    (fun _ _ => (loss_range _).2)).trans ?_
  norm_num [show Fintype.card Axis = 3 from rfl]

lemma site_energy_box (N : Shape) : Box 7 (siteEnergy (0:Site N)) := by
  refine ⟨?_,fun U => ?_,fun U V e => ?_⟩
  · have t : Continuous (fun U : Field N => pointCost U 0) :=
      continuous_finsetSum _ fun j _ => Vacuum.defect_continuous.comp
        (face_continuous _ _ _)
    exact (Complex.continuous_ofReal.measurable.comp t.measurable).div_const _
  · rw [siteEnergy,norm_div,Complex.norm_real,Real.norm_of_nonneg (point_pos U _)]
    norm_num
    linarith only [site_limit U 0]
  have y (i : Axis) := e 0 i (by simp)
  have b (i j : Axis) : U (Torus.step 0 i,j) = V (Torus.step 0 i,j) := by
    refine e _ _ fun d => ?_
    rw [Torus.step,zero_add]
    by_cases h : d = i
    · subst d
      rw [Pi.single_eq_same]
      rw [← Nat.cast_one (R:=ZMod (N i).val),ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (by decide)
    simp [Pi.single_eq_of_ne h]
  simp only [siteEnergy,pointCost,face,y,b]

lemma energy_sites (U : Field N) : (Torus.energy U:ℂ) = 6 * ∑ x, siteEnergy x U := by
  change ((∑ x, pointCost U x:ℝ):ℂ) = _
  simp only [Complex.ofReal_sum,mul_sum,siteEnergy]
  exact sum_congr rfl fun _ _ => by ring

lemma site_energy_shift (x : Site N) :
    (fun U => siteEnergy (0:Site N) (slide (x+pivot N-pivot N) U)) = siteEnergy x := by
  funext U
  simp only [siteEnergy,pointCost,face_slide,add_sub_cancel_right,show addr x 0 = x from zero_add _]

end YMCS.Marked.Shell.LocalPhase
end
