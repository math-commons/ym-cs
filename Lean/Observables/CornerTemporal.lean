import CornerCommute

/-!
# The time pair converges to the stationary Gram form
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}

omit [CompleteSpace E] in
lemma temporal_at (g : Theory l F ψ) (p : Upper a) (q : Upper b) (t : ℝ≥0) :
    signAt 2 b * plane l
      (pairPlan 2 (InfiniteBox.shift a (axis 2 t)) (InfiniteBox.shift b (axis 2 t))) =
      ⟪ψ (liftWord b),F.T (2*t) (ψ (liftWord a))⟫_ℂ := by
  have u : 0 ≤ axis 2 (t:ℝ) 2 := by rw [axial]; exact t.2
  have i := shift_upper p u
  have j := shift_upper q u
  rw [liftWord,dif_pos q,liftWord,dif_pos p,temporal_entry g]
  have z : Function.Injective
      (pairPlan 2 (InfiniteBox.shift a (axis 2 t)) (InfiniteBox.shift b (axis 2 t))).pos :=
    pair_inj i j
  rw [plane_translate l z (axis 2 t),slide_pair]
  simp only [NNReal.coe_mul,NNReal.coe_ofNat]
  rfl

lemma temporal (s : Scalar l r) (g : Theory l F ψ) (p : Upper a) (q : Upper b) :
    Tendsto (fun t : ℝ => signAt 2 b * plane l
      (pairPlan 2 (InfiniteBox.shift a (axis 2 t)) (InfiniteBox.shift b (axis 2 t)))) atTop
      (𝓝 ⟪ψ (liftWord b),vacuumPart F (ψ (liftWord a))⟫_ℂ) := by
  obtain ⟨_,_,v,w⟩ := scalar_gap s
  have h := (tendsto_const_nhds (x:=ψ (liftWord b))).inner
    (time_limit v (w g) 0 (ψ (liftWord a))) (𝕜:=ℂ)
  refine (h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t a'
  have e := temporal_at g p q ⟨t,a'⟩
  let τ : ℝ≥0 := ⟨t,a'⟩
  have z : (2*t-0).toNNReal = 2*τ := by
    ext
    rw [sub_zero,Real.coe_toNNReal _ (by positivity),NNReal.coe_mul,NNReal.coe_ofNat]
    rfl
  simp only [Function.comp_apply,id_eq,z]
  exact e.symm

#print axioms temporal_at
#print axioms temporal

end YMCS.Marked.Corner.Clover
