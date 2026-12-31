import ParityWilsonWard
import CloverAdjoint
import CellSlide
/-!
# The bare odd Wilson Hessian annihilates constant connections

Full inversion kills its pairing of two constants. Averaging one
argument over translations then eliminates every mixed pairing with
a constant. This concerns the quadratic coefficient at the identity.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}

open YMCS.Marked.Reversal

def translate (v : Site N) : Vars N →L[ℝ] Vars N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u i => u ((i.1.1+v,i.1.2),i.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def inversion : Vars N →L[ℝ] Vars N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u i => -u ((start i.1.1 i.1.2,i.1.2),i.2)
    map_add' := by intro u w; funext i; simp [add_comm]
    map_smul' := by intro a u; funext i; simp }

theorem slide (v : Site N) (u : Vars N) : odd (translate v u) = odd u := by
  have r : Vacuum.lift (assemble N (translate v u)) =
      Rigid.slide v (Vacuum.lift (assemble N u)) := rfl
  rw [odd,odd,ratio,ratio,r,Rigid.slide_det]

lemma invert_det (U : Field N) : determinant 1 (pull U) = conj (determinant 1 U) := by
  simp [determinant,dirac_rev,Matrix.det_submatrix_equiv_self,Matrix.det_conjTranspose]

lemma free_real :
    conj (determinant 1 (1:Field N)) = determinant 1 (1:Field N) := by
  rw [← invert_det]
  have h : pull (1:Field N) = 1 := by funext; simp [pull,rearrange]
  rw [h]

theorem invert (u : Vars N) : odd (inversion u) = -odd u := by
  have r : Vacuum.lift (assemble N (inversion u)) = pull (Vacuum.lift (assemble N u)) := by
    funext e
    exact Link.opposite (fun i => u ((start e.1 e.2,e.2),i)) 1
  have e : ratio (inversion u) = conj (ratio u) := by
    rw [ratio,ratio,r,invert_det,map_div₀,free_real]
  rw [odd,odd,e,Complex.conj_im]

lemma transform (T : Vars N →L[ℝ] Vars N) (s : ℝ)
    (d : ∀ u, odd (T u) = s * odd u) (u v : Vars N) :
    D₂ odd 0 (T u) (T v) = s * D₂ odd 0 u v := by
  let W := s • ContinuousLinearMap.id ℝ ℝ
  have h : odd ∘ T = W ∘ odd := funext d
  have f : ContDiffAt ℝ ω odd (T 0) := by rw [map_zero]; exact odd_smooth
  have g := comp₂ (x:=0) T.contDiff.contDiffAt f u v
  rw [h,linear₂ W odd_smooth,map_zero,odd_stationary,show D₁ T 0 = T from T.hasFDerivAt.fderiv,
    _root_.zero_apply,zero_add] at g
  exact g.symm

def constant (a : Axis → Axis → ℝ) : Vars N := fun i => a i.2 i.1.2

theorem both_constant (a b : Axis → Axis → ℝ) :
    D₂ odd (0:Vars N) (constant a) (constant b) = 0 := by
  have t := transform (inversion (N:=N)) (-1) (fun u => by rw [invert,neg_one_mul])
    (constant a) (constant b)
  change D₂ odd (0:Vars N) (-constant a) (-constant b) = _ at t
  rw [map_neg,map_neg,_root_.neg_apply,neg_neg] at t
  linarith

theorem harmonic (u : Vars N) (a : Axis → Axis → ℝ) :
    D₂ odd 0 u (constant a) = 0 := by
  let b := fun c i => ∑ x, u ((x,i),c)
  have eq : ∑ v : Site N, translate v u = constant b := by
    funext j
    rw [Finset.sum_apply]
    exact Fintype.sum_equiv (Equiv.addLeft j.1.1) _ (fun x => u ((x,j.1.2),j.2))
      (fun _ => rfl)
  have e (v : Site N) : D₂ odd 0 (translate v u) (constant a) = D₂ odd 0 u (constant a) := by
    exact (transform (translate v) 1 (fun y => by rw [slide,one_mul]) u (constant a)).trans
      (one_mul _)
  have t := both_constant (N:=N) b a
  rw [← eq,map_sum,_root_.sum_apply] at t
  simp only [e,sum_const,card_univ,nsmul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (by positivity)

#print axioms invert
#print axioms both_constant
#print axioms harmonic

end YMCS.Curvature.Block.Wilson
end
