import ConeJacobian
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section


def pack : Four →ₗ[ℝ] Block where
  toFun z := z.1 • (1:Block) + lie z.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,plus,add_smul]; abel
  map_smul' a x := by simp [times,smul_add,smul_smul]

def coords : Block →ₗ[ℝ] Four where
  toFun U := ((U 0 0).re,unpack U)
  map_add' U V := by
    apply Prod.ext
    · simp
    · ext i; fin_cases i <;> simp [unpack,color]
  map_smul' a U := by
    apply Prod.ext
    · simp
    · ext i; fin_cases i <;> simp [unpack,color]

theorem left (z : Four) : coords (pack z) = z := by
  apply Prod.ext
  · simp [pack,coords,lie,algebra]
  · ext i
    fin_cases i <;> simp [coords,unpack,color,pack,lie,algebra,one_apply,
      show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]

theorem row (U : Block) (j : Color) : pack (coords U) 0 j = U 0 j := by
  fin_cases j <;> apply Complex.ext <;>
    simp [pack,coords,lie,algebra,unpack,color,one_apply,
      show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

theorem same {A B : Block} (h : ∀ j, A 0 j = B 0 j) : coords A = coords B := by
  simp [coords,unpack,color,h]

theorem right (g : SU) : pack (coords g.val) = g.val := by
  ext i j
  fin_cases i
  · exact row g.val j
  · obtain ⟨u,v⟩ := quaternion g
    fin_cases j <;> apply Complex.ext <;>
      simp [pack,coords,lie,algebra,unpack,color,one_apply,u,v,
        show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

theorem angular (x : Triple) : coords (move x).val = radial x := by
  have e : (move x).val = pack (radial x) := by
    rw [cosine]
    exact congrArg (_ + ·) (times (Real.sinc ‖x‖) x).symm
  rw [e,left]

def spin (g : SU) : Four →ₗ[ℝ] Four where
  toFun z := coords (pack z * g.val)
  map_add' _ _ := by rw [map_add,add_mul,map_add]
  map_smul' a _ := by rw [map_smul,Matrix.smul_mul,map_smul]; rfl

lemma spin_comp (g f : SU) (z : Four) :
    spin f (spin g z) = spin (g*f) z := by
  change coords (pack (coords (pack z * g.val)) * f.val) = coords (pack z * (g.val*f.val))
  rw [← mul_assoc]
  apply same
  intro j
  simp only [Matrix.mul_apply,row]

lemma spin_one (z : Four) : spin 1 z = z := by
  change coords (pack z * 1) = z
  rw [mul_one,left]

lemma spin_inv (g : SU) (z : Four) : spin g⁻¹ (spin g z) = z := by
  rw [spin_comp,mul_inv_cancel,spin_one]

lemma spin_link (g f : SU) (r : ℝ) :
    spin f (r • coords g.val) = r • coords (g*f).val := by
  rw [map_smul]
  change r • coords (pack (coords g.val) * f.val) = _
  rw [right]
  rfl

end
end YMCS.Torus.Vacuum.Angular
