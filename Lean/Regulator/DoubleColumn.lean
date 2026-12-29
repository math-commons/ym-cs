import ColourCosine
import Mathlib.LinearAlgebra.Matrix.SchurComplement
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

abbrev Four := ℝ × Triple
abbrev Two := Fin 2 → ℝ

theorem switch_columns (A : Two →ₗ[ℝ] Four) (B : Four →ₗ[ℝ] Two) :
    LinearMap.det (1 + A.comp B) = LinearMap.det (1 + B.comp A) := by
  let b := Module.finBasis ℝ Four
  let c := Pi.basisFun ℝ (Fin 2)
  rw [← LinearMap.det_toMatrix b,← LinearMap.det_toMatrix c,map_add,map_add,
    LinearMap.toMatrix_one,LinearMap.toMatrix_one,LinearMap.toMatrix_comp _ c _,
    LinearMap.toMatrix_comp c b c,det_one_add_mul_comm]

def readTwo (x : Triple) : Four →ₗ[ℝ] Two :=
  LinearMap.pi fun i => if i = 0 then LinearMap.fst ℝ ℝ Triple else
    ((innerSL ℝ x).toLinearMap.comp (LinearMap.snd ℝ ℝ Triple))

def writeTwo (x : Triple) (c u v w : ℝ) : Two →ₗ[ℝ] Four where
  toFun y := ((c-1)*y 0 + u*y 1,(v*y 0 + w*y 1) • x)
  map_add' y z := by
    simp only [Pi.add_apply,Prod.mk_add_mk,mul_add]
    apply Prod.ext
    · simp only; ring
    · simp only [add_smul]; abel
  map_smul' a y := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Prod.smul_mk,smul_smul]
    apply Prod.ext
    · simp only; ring
    · simp only; congr 1; ring

theorem project_two (x : Triple) (c u v w : ℝ) :
    LinearMap.det (1 + (writeTwo x c u v w).comp (readTwo x)) =
      c * (1+w*‖x‖^2) - u*v*‖x‖^2 := by
  rw [switch_columns,← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)),
    map_add,LinearMap.toMatrix_one,det_fin_two]
  simp [readTwo,writeTwo,real_inner_smul_right]
  ring

def stretch (r : ℝ) : Four →ₗ[ℝ] Four :=
  LinearMap.prodMap 1 (r • 1)

lemma stretch_det (r : ℝ) : LinearMap.det (stretch r) = r^3 := by
  rw [stretch,LinearMap.det_prodMap,LinearMap.det_smul]
  simp [Triple,Axis]

end
end YMCS.Torus.Vacuum.Angular
