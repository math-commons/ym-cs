import StripCutWordOSActual
/-! Relabeling and independent time translation define an isometry between the corresponding finite spans. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A B : Law}

structure Link (A B : Law) where
  index : ℕ → ℕ
  lag : ℕ → ℝ≥0
  entry : ∀ b : ℝ, 0 < b → ∀ i j, A.data b i j =
    B.data (b + lag i + lag j) (index i) (index j)

def Link.point (u : Link A B) (x : Point A) : Point B :=
  ⟨u.index x.label,x.time+u.lag x.label,add_pos_of_pos_of_nonneg x.pos (u.lag x.label).property⟩

lemma Link.pair (u : Link A B) (x y : Point A) :
    kernel (u.point x) (u.point y) = kernel x y := by
  simp only [kernel,Link.point,u.entry _ (add_pos x.pos y.pos)]
  congr 1
  ring

def Link.linear (u : Link A B) : Pre A →ₗ[ℂ] Pre B := Finsupp.lmapDomain ℂ ℂ u.point

lemma Link.single (u : Link A B) (x : Point A) (b : ℂ) :
    u.linear (Finsupp.single x b) = Finsupp.single (u.point x) b := by
  simp [Link.linear]

lemma Link.form (u : Link A B) (f g : Pre A) :
    ⟪u.linear f,u.linear g⟫_ℂ = ⟪f,g⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,inner_add_left,hx,hy]
  | single x a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add,inner_add_right,hx,hy]
    | single y b => rw [u.single,u.single,inner_single,inner_single,u.pair]

lemma Link.norm (u : Link A B) (f : Pre A) : ‖u.linear f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← inner_self_eq_norm_sq (𝕜 := ℂ),u.form,inner_self_eq_norm_sq]

def Link.cont (u : Link A B) : Pre A →L[ℂ] Pre B :=
  u.linear.mkContinuous 1 fun f => by rw [one_mul,u.norm]

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
