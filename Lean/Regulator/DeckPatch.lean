import DoubleApply
import ClosedDomains
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

open Slice.Continuation Germ ScoreRows.Propagation ScoreRows.Propagation.Conversion

def Angles (a : Double M N) (t b : ℝ) (U : Field M) (V : Field N) :=
  ∃ (u : AngleSlot M → ℝ) (g : Frames M) (i : Frames N), ‖u‖ ≤ b ∧
    U = rotate g (expPoint t u) ∧ V = rotate i (a.copy (expPoint t u))

variable {b : ℝ} {a : Double M N}

lemma Angles.circle (e : Angles a t b U V) (gate : Gate t) (r : b ≤ 1) :
    Circle a (t*b) U V := by
  obtain ⟨v,i,j,g,x,y⟩ := e
  refine ⟨angleInput t v,i,j,?_,?_,?_⟩
  · have p := gate.pos
    rw [angleInput,atField,norm_smul,Real.norm_of_nonneg p.le]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    refine le_trans ?_ ((gate.inside (g.trans r)).trans g)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun u =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun c => ?_
    exact norm_le_pi_norm (enter t v) (u,c)
  · rw [angleInput,gate.reads (unit_box (g.trans r)),x]
  · rw [angleInput,gate.reads (unit_box (g.trans r)),y]

lemma Double.angles (a : Double M N) (h : Reenters t b U) :
    Angles a t b U (a.copy U) := by
  obtain ⟨_,⟨u,h,rfl⟩,g,e⟩ := h
  have f : U = rotate g⁻¹ (expPoint t u) := by
    rw [e]
    funext i
    simp [rotate,mul_assoc]
  refine ⟨u,g⁻¹,g⁻¹ ∘ a.project,by simpa using h,f,?_⟩
  rw [f]
  funext i
  simp only [Double.copy,rotate,Function.comp_apply,a.step]

lemma angles_center (a : Double M N) (h : 0 ≤ b) (gate : Gate t) :
    Angles a t b 1 1 := by
  have z : expPoint (M := M) t 0 = 1 := by
    rw [← gate.reads (unit_box (show ‖(0:AngleSlot M → ℝ)‖ ≤ 1 by simp)),gate_zero]
    simp [atField,lift_zero]
  refine ⟨0,1,1,by simpa using h,?_,?_⟩ <;> rw [z] <;> funext i <;> simp [rotate,Double.copy]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
