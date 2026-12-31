import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
/-!
# Wick algebra for a prefix of transported Gaussian noises

All matrices act on the common microscopic curl coordinates. The forms
are the coefficients of the squares, with no additional factors of 1/2.
The three arguments of tri refer in order to XY, HX, HY.
-/
set_option autoImplicit false
noncomputable section
open Matrix
namespace YMCS.CloverTail.Gaussian
variable {ι : Type} [Fintype ι]
variable (K X Y S A B : Matrix ι ι ℝ)

def tri (K X Y A B D : Matrix ι ι ℝ) := 8 * trace (K * B * X * A * Y * D)

def pair (X Y S : Matrix ι ι ℝ) := (2:ℝ) • (X * S * Y + Y * S * X)

def arm (K X Y S : Matrix ι ι ℝ) := K * S * X * S * Y + Y * S * X * S * K

def tree (K X Y S : Matrix ι ι ℝ) := (4:ℝ) • (arm K X Y S + arm K Y X S + arm X K Y S)

theorem pair_step : pair X Y (S+A) = pair X Y S + pair X Y A := by
  simp only [pair,Matrix.add_mul,Matrix.mul_add]
  module

theorem tree_step :
    tree K X Y (S+A) = tree K X Y S + tree K X Y A +
      pair K (pair X Y S) A + pair X (pair K Y S) A + pair Y (pair K X S) A := by
  simp only [tree,arm,pair,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc]
  module

lemma rotate : tri K X Y A B S = tri X Y K S A B := by
  unfold tri
  rw [show K * B * X * A * Y * S = (K * B) * (X * A * Y * S) by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable {K X Y S A B}
lemma flip (k : Kᵀ = K) (x : Xᵀ = X) (y : Yᵀ = Y)
    (s : Sᵀ = S) (a : Aᵀ = A) (b : Bᵀ = B) :
    tri K X Y A B S = tri K Y X A S B := by
  unfold tri
  rw [← trace_transpose,transpose_mul,transpose_mul,transpose_mul,transpose_mul,transpose_mul,
    k,x,y,s,a,b]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ K]
  simp only [Matrix.mul_assoc]

lemma back (k : Kᵀ = K) (x : Xᵀ = X) (y : Yᵀ = Y)
    (s : Sᵀ = S) (a : Aᵀ = A) (b : Bᵀ = B) :
    trace (Y * A * X * B * K * S) = trace (K * B * X * A * Y * S) := by
  rw [← trace_transpose,transpose_mul,transpose_mul,transpose_mul,transpose_mul,transpose_mul,
    k,x,y,s,a,b,trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma arm_trace (k : Kᵀ = K) (x : Xᵀ = X) (y : Yᵀ = Y)
    (s : Sᵀ = S) (a : Aᵀ = A) :
    4 * trace (arm K X Y S * A) = tri K X Y S S A := by
  rw [arm,Matrix.add_mul,trace_add,back k x y a s s,tri]
  ring

theorem tree_trace (k : Kᵀ = K) (x : Xᵀ = X) (y : Yᵀ = Y)
    (s : Sᵀ = S) (a : Aᵀ = A) :
    trace (tree K X Y S * A) = tri K X Y A S S + tri K X Y S A S + tri K X Y S S A := by
  simp only [tree,Matrix.smul_mul,Matrix.add_mul,trace_smul,smul_eq_mul,trace_add,mul_add]
  rw [arm_trace k x y s a,arm_trace k y x s a,arm_trace x k y s a,flip k y x a s s,
    rotate X K Y A S S,flip k y x s a s]
  ring

#print axioms tree_step
#print axioms tree_trace

lemma pair_symm (k : Kᵀ = K) (x : Xᵀ = X) (s : Sᵀ = S) :
    (pair K X S)ᵀ = pair K X S := by
  simp only [pair,transpose_smul,transpose_add,transpose_mul,k,x,s,Matrix.mul_assoc]
  rw [add_comm]

lemma pair_trace (x : Xᵀ = X) (y : Yᵀ = Y) (a : Aᵀ = A) (b : Bᵀ = B) :
    trace (pair X Y A * B) = 4 * trace (X * A * Y * B) := by
  have d : trace (Y * A * X * B) = trace (X * A * Y * B) := by
    rw [← trace_transpose,transpose_mul,transpose_mul,transpose_mul,x,y,a,b,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [pair,Matrix.smul_mul,Matrix.add_mul,trace_smul,smul_eq_mul,trace_add,d]
  ring

lemma attach (k : Kᵀ = K) (x : Xᵀ = X) (y : Yᵀ = Y)
    (s : Sᵀ = S) (a : Aᵀ = A) (b : Bᵀ = B) :
    4 * trace (X * A * pair K Y S * B) = tri K X Y A B S + tri K X Y B A S := by
  have d := back k y x b a s
  have v : trace (X * A * K * S * Y * B) = trace (K * S * Y * B * X * A) := by
    rw [show X * A * K * S * Y * B = (X * A) * (K * S * Y * B) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [flip k x y s a b,flip k x y s b a]
  simp only [pair,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    trace_smul,smul_eq_mul,trace_add,← Matrix.mul_assoc,d,v,tri]
  ring

theorem memory (k : Kᵀ = K) (x : Xᵀ = X) (y : Yᵀ = Y)
    (s : Sᵀ = S) (a : Aᵀ = A) :
    trace (tree K X Y S * A) +
      2 * trace (X * A * pair K Y S * A) + 2 * trace (Y * A * pair K X S * A) =
    tri K X Y A S S + tri K X Y S A S + tri K X Y S S A +
      tri K X Y A S A + tri K X Y A A S := by
  have d := attach k x y s a a
  have e := attach k y x s a a
  rw [flip k y x s a a] at e
  rw [tree_trace k x y s a]
  linarith only [d,e]

theorem correction (k : Kᵀ = K) (x : Xᵀ = X) (y : Yᵀ = Y)
    (s : Sᵀ = S) (a : Aᵀ = A) (b : Bᵀ = B) :
    trace (pair X (pair K Y S) B * A) + trace (pair Y (pair K X S) B * A) =
      tri K X Y A S B + tri K X Y B S A + tri K X Y A B S + tri K X Y B A S := by
  rw [pair_trace x (pair_symm k y s) b a,pair_trace y (pair_symm k x s) b a,
    attach k x y s b a,attach k y x s b a,flip k y x s b a,flip k y x s a b]
  ring

#print axioms pair_step
#print axioms memory
#print axioms correction

theorem increment (k : Kᵀ = K) (x : Xᵀ = X) (y : Yᵀ = Y)
    (s : Sᵀ = S) (a : Aᵀ = A) :
    tri K X Y A A A + 2 * trace (K * A * pair X Y S * A) +
      2 * trace (X * A * pair K Y S * A) + 2 * trace (Y * A * pair K X S * A) +
      trace (tree K X Y S * A) =
    tri K X Y (S+A) (S+A) (S+A) - tri K X Y S S S := by
  have d := attach x k y s a a
  rw [rotate X K Y S A A,flip k y x a s a] at d
  have e := memory k x y s a
  have z : tri K X Y (S+A) (S+A) (S+A) =
      tri K X Y S S S + tri K X Y A S S + tri K X Y S A S + tri K X Y S S A +
      tri K X Y A S A + tri K X Y A A S + tri K X Y S A A + tri K X Y A A A := by
    simp only [tri,Matrix.mul_add,Matrix.add_mul,trace_add]
    ring
  rw [z]
  linarith only [d,e]

def trilinear (K X Y : Matrix ι ι ℝ) (w : ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun A := {
    toFun B := {
      toFun D := w * tri K X Y A B D
      map_add' := by intros; simp only [tri,trace_add,mul_add]
      map_smul' := by
        intros
        simp only [tri,Matrix.mul_smul,trace_smul,smul_eq_mul,RingHom.id_apply]
        ring }
    map_add' := by
      intros
      ext
      simp only [tri,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Matrix.add_mul,trace_add,mul_add]
    map_smul' := by
      intros
      ext
      simp only [tri,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
        smul_eq_mul,RingHom.id_apply]
      ring }
  map_add' := by
    intros
    ext
    simp only [tri,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Matrix.add_mul,trace_add,mul_add]
  map_smul' := by
    intros
    ext
    simp only [tri,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
      smul_eq_mul,RingHom.id_apply]
    ring

#print axioms increment
#print axioms trilinear

end YMCS.CloverTail.Gaussian
end
