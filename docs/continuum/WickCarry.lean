import WickEvaluation
import ParityGaussianCarry
/-!
# Propagation of all seven Gaussian fields across one conditional integration

Matrices here use the unscaled microscopic field. Scale factors are
inserted only after closing the three legs.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace Matrix
namespace YMCS.CloverTail.Moments
open YMCS.Curvature.Block.Matching
open YMCS.CloverTail.Gaussian
variable {ι E F : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {P : E → ι → ℝ} {Q : F → ι → ℝ} {K X Y S C : Mat ι} {f g h : E → ℝ}

lemma arm_symm (hk : Kᵀ = K) (hx : Xᵀ = X) (hy : Yᵀ = Y) (hs : Sᵀ = S) :
    (arm K X Y S)ᵀ = arm K X Y S := by
  simp only [arm,Matrix.transpose_add,Matrix.transpose_mul,hk,hx,hy,hs,Matrix.mul_assoc]
  rw [add_comm]

lemma tree_symm (hk : Kᵀ = K) (hx : Xᵀ = X) (hy : Yᵀ = Y) (hs : Sᵀ = S) :
    (tree K X Y S)ᵀ = tree K X Y S := by
  rw [tree,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_add,
      arm_symm hk hx hy hs,arm_symm hk hy hx hs,arm_symm hx hk hy hs]

structure Step (T : Stage E F) (P : E → ι → ℝ) (Q : F → ι → ℝ) (C : Mat ι) : Prop where
  origin : Q 0 = 0
  law : ∀ a, Evaluation (T.law a) P C (Q a)

namespace Step
variable {T : Stage E F} (d : Step T P Q C)
include d

lemma symm : Cᵀ = C := (d.law 0).symm

lemma mean (a : Form P X f) : Form Q X (T.mean f) := by
  refine ⟨a.symm,fun z => ?_⟩
  rw [Stage.mean,Stage.mean,(d.law z).mean a,(d.law 0).mean a,d.origin,quad_zero]
  ring

lemma cov (a : Form P X f) (b : Form P Y g) :
    Form Q (pair X Y C) (T.pair f g) := by
  refine ⟨pair_symm a.symm b.symm d.symm,fun z => ?_⟩
  rw [Stage.pair,Stage.pair,(d.law z).cov a b,(d.law 0).cov a b,d.origin,quad_zero]
  ring

lemma third (k : Form P K h) (a : Form P X f) (b : Form P Y g) :
    Form Q (tree K X Y C) (T.triple h f g) := by
  refine ⟨tree_symm k.symm a.symm b.symm d.symm,fun z => ?_⟩
  rw [Stage.triple,Stage.triple,(d.law z).third k a b,(d.law 0).third k a b,
    d.origin,quad_zero]
  ring

end Step

structure State (P : E → ι → ℝ) (K X Y S : Mat ι) (u : ResponseState E) : Prop where
  symm : Sᵀ = S
  phase : Form P K u.H
  left : Form P X u.X
  right : Form P Y u.Y
  pairXY : Form P (pair X Y S) u.XY
  pairHX : Form P (pair K X S) u.HX
  pairHY : Form P (pair K Y S) u.HY
  triple : Form P (tree K X Y S) u.HXY
  xy_zero : u.XY 0 = 0
  triple_zero : u.HXY 0 = 0

namespace State
variable {u : ResponseState E} {T : Stage E F}

theorem start (a : Poly h) (b : Poly f) (c : Poly g)
    (k : Form P K h) (x : Form P X f) (y : Form P Y g) :
    State P K X Y 0 (ResponseState.start a b c) := by
  have z : Form P 0 (fun _ => 0) := ⟨by simp,fun _ => by simp [quad]⟩
  refine ⟨by simp,k,x,y,?_,?_,?_,?_,rfl,rfl⟩ <;>
    simpa only [pair,tree,arm,Matrix.mul_zero,Matrix.zero_mul,add_zero,smul_zero,
      ResponseState.start] using z

theorem advance (s : State P K X Y S u) (d : Step T P Q C) :
    State Q K X Y (S+C) (u.advance T) := by
  refine ⟨by rw [Matrix.transpose_add,s.symm,d.symm],
    d.mean s.phase,d.mean s.left,d.mean s.right,?_,?_,?_,?_,
    (u.centered T).1,(u.centered T).2⟩
  · rw [pair_step]
    exact ((d.mean s.pairXY).add (d.cov s.left s.right)).recenter
  · rw [pair_step]
    exact (d.mean s.pairHX).add (d.cov s.phase s.left)
  · rw [pair_step]
    exact (d.mean s.pairHY).add (d.cov s.phase s.right)
  · have r := (((((d.third s.phase s.left s.right).add (d.cov s.phase s.pairXY)).add
        (d.cov s.left s.pairHY)).add (d.cov s.right s.pairHX)).add (d.mean s.triple)).recenter
    rw [tree_step,show tree K X Y S + tree K X Y C + pair K (pair X Y S) C +
          pair X (pair K Y S) C + pair Y (pair K X S) C =
          tree K X Y C + pair K (pair X Y S) C + pair X (pair K Y S) C +
          pair Y (pair K X S) C + tree K X Y S by ac_rfl]
    exact r

theorem response {μ : Average E} (s : State P K X Y S u) (d : Evaluation μ P C 0) :
    u.response μ = tri K X Y C C C + 2 * (K*C*pair X Y S*C).trace +
      2 * (X*C*pair K Y S*C).trace + 2 * (Y*C*pair K X S*C).trace +
      (tree K X Y S*C).trace := by
  rw [ResponseState.response,d.third s.phase s.left s.right,
    d.cov s.phase s.pairXY,d.cov s.left s.pairHY,d.cov s.right s.pairHX,
    d.mean s.triple,s.triple_zero]
  simp only [quad_zero,add_zero,zero_add]

theorem increment (s : State P K X Y S u) (d : Step T P Q C) :
    u.increment T = tri K X Y C C C + 2 * (K*C*pair X Y S*C).trace +
      2 * (X*C*pair K Y S*C).trace + 2 * (Y*C*pair K X S*C).trace +
      (tree K X Y S*C).trace := by
  have e := d.law 0
  rw [d.origin] at e
  exact s.response e

#print axioms response
#print axioms increment
#print axioms start
#print axioms advance

end State

end YMCS.CloverTail.Moments
end
