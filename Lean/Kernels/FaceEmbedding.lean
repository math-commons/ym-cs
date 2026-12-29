import Compare
import AxialRoute
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers

open YM.Lattice (separation component_le)
open YM.Next.Free (crossW)

lemma axis_dist (h : Fits M n) (X Y : Big n) (i : Axis) :
    (Ward.Path.offset (proj h Y) (proj h X) i).natAbs ≤ separation X Y := by
  let v := YM.Lattice.lift (X-Y)
  have e : (proj h X i - proj h Y i) = (v i.succ : ZMod (M i).val) := by
    change (proj h X - proj h Y) i = _
    rw [← map_sub,project, ← map_intCast (ZMod.castHom (h i) (ZMod (M i).val))]
    exact congrArg (ZMod.castHom (h i) (ZMod (M i).val)) (ZMod.coe_valMinAbs _).symm
  rw [Ward.Path.offset,e]
  exact (YM.Next.Free.below_wrap (M i) v i.succ).trans (component_le _ _)

lemma separation_bound (h : Fits M n) (X Y : Big n) :
    Ward.Path.length (proj h X) (proj h Y) ≤ 3 * (separation X Y : ℝ) := by
  calc
    _ ≤ ∑ _ : Axis, (separation X Y : ℝ) :=
      sum_le_sum fun i _ => Nat.cast_le.mpr (axis_dist h X Y i)
    _ = _ := by simp [Axis]

lemma loses_three (h : Fits M n) (l : ℕ+) (X : Big (n*l)) (Y : Big n)
    {μ : ℝ} (hm : 0 ≤ μ) :
    Powers.penalty (μ/3) l (proj (bigger l h) X) (proj h Y) ≤ crossW (ratio n l) μ X Y := by
  rw [Powers.penalty,unitAt,unitAt,Ward.Path.scaled (by positivity),← commute h l Y,crossW]
  apply Real.exp_le_exp.mpr
  have b := separation_bound (bigger l h) X ((ratio n l).embed Y)
  change μ/3 * ((l.val:ℝ)⁻¹ * (|(1:ℝ)| * Ward.Path.length (proj (bigger l h) X)
    (proj (bigger l h) ((ratio n l).embed Y)))) ≤
    μ * ((separation X ((ratio n l).embed Y):ℝ) / l.val)
  rw [abs_one, one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity))
  exact le_of_eq (by ring)

def tap (a : Axis → Angle M) (z : Face M) :=
  (curl (Prediction.d M) (a z.1.2) (feet z) z.1.1.2 z.2).re

def choosePlane (x : Site M) (k : Axis) (i j : YM.Axis) : Face M → ℝ :=
  Fin.cases 0 (fun a : Axis => Fin.cases 0
    (fun b : Axis => fun z => if z = (((x,a),k),b) then (1:ℝ) else 0) j) i

def embedFace (h : Fits M n) (k : Axis) (y : Body 2 n) :=
  choosePlane (proj h y.1) k (plaqEquiv.symm y.2).val.1 (plaqEquiv.symm y.2).val.2

lemma testFace (h : Fits M n) (k : Axis) (y : Body 2 n) (a : Axis → Angle M) :
    ∑ z, embedFace h k y z * tap a z = (d 1 n *ᵥ up h (a k)) y := by
  obtain ⟨X,b⟩ := y
  obtain ⟨p,rfl⟩ := plaqEquiv.surjective b
  simp only [embedFace,Equiv.symm_apply_apply]
  obtain ⟨⟨i,j⟩,e⟩ := p
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (lt_irrefl (0:YM.Axis) e)
    | succ j =>
      change ∑ z : Face M, (0:ℝ) * tap a z = (d 1 n *ᵥ up h (a k)) (X,plaquette (mixed j))
      simp [curl_zero]
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ e)
    | succ j =>
      have e' : i < j := Fin.succ_lt_succ_iff.mp e
      change ∑ z, (if z = (((proj h X,i),k),j) then (1:ℝ) else 0) * tap a z =
        (d 1 n *ᵥ up h (a k)) (X,plane i j e')
      rw [curl_up]
      simp only [ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',mem_univ,ite_true]
      simp [tap,feet,AnalyticHistory.tail]

lemma priceFace (h : Fits M n) (l : ℕ+) (k : Axis) (X : Big (n*l)) (y : Body 2 n)
    {μ : ℝ} (hm : 0 ≤ μ) :
    ∑ z, Powers.penalty (μ/3) l (proj (bigger l h) X) (feet z) * ‖embedFace h k y z‖ ≤
      crossW (ratio n l) μ X y.1 := by
  obtain ⟨Y,b⟩ := y
  let w := fun z : Face M => Powers.penalty (μ/3) l (proj (bigger l h) X) (feet z)
  suffices ∀ i j, ∑ z, w z * ‖choosePlane (proj h Y) k i j z‖ ≤ crossW (ratio n l) μ X Y from
    this _ _
  intro i j
  cases i using Fin.cases with
  | zero => simp [choosePlane,crossW,Real.exp_nonneg]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [choosePlane,crossW,Real.exp_nonneg]
    | succ j =>
      change ∑ z, w z * ‖(if z = (((proj h Y,i),k),j) then (1:ℝ) else 0)‖ ≤ _
      simp only [apply_ite norm,norm_one,norm_zero,mul_ite,mul_one,mul_zero,
        sum_ite_eq',mem_univ,ite_true]
      exact loses_three h l X Y hm
def basis3 (k : Axis) (v : AngleSlot M) :=
  Vacuum.components (vel (assemble M (Pi.single v 1))) k

lemma basis_real (k : Axis) (v : AngleSlot M) : Schur.RealField (basis3 k v) := by
  funext x i; exact Vacuum.real_color _ _

lemma entry (k : Axis) (v : AngleSlot M) (x : Site M) (i : Axis) :
    (basis3 k v x i).re = ((Pi.single ((x,i),k) (1 : ℝ) : Row M) v) := by
  rw [basis3,Vacuum.components,vel,color_algebra,Complex.ofReal_re]
  change (Pi.single v (1:ℝ) : Row M) ((x,i),k) = _
  simp [Pi.single_apply,eq_comm]

lemma given (y : Face M) (v : AngleSlot M) :
    incidence y v = (curl (Prediction.d _) (basis3 y.1.2 v) (feet y) y.1.1.2 y.2).re := by
  simp only [curl,Complex.add_re,Complex.sub_re,entry]
  rfl

lemma focus_apply {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    (B : Branch l M β τ F) (x : Site (fine l M)) (i j k : Axis) (v : AngleSlot M) :
    diff (unrotated B) (((x,i),k),j) v =
      (curl (Prediction.d _) (Axial.focus B k v) x i j).re := by
  simp only [curl,Complex.add_re,Complex.sub_re,Axial.component_read]
  rfl
lemma testBasis (h : Fits M n) (k : Axis) (y : Body 2 n) (v : AngleSlot M) :
    ∑ z, embedFace h k y z * incidence z v = (d 1 n *ᵥ up h (basis3 k v)) y := by
  simp_rw [given]
  exact testFace h k y (fun j => basis3 j v)

end YMCS.Descent
