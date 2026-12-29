import FusionUnique
/-!
# Separated one-color line limits imply all Wick moment limits
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
variable {I : Type} [Fintype I]
variable {l r n : ℕ} {c : Free.Span} {d u v : ℝ}

variable {α : Type} {U : Filter α} {z : ℂ}
variable {A : α → Lines I} {W : α → ℂ}

def LinesAt (U : Filter α) (A : α → Lines I) (z : ℂ) :=
  ∀ x y, base y ≠ base x → Tendsto (fun a => A a x y) U (𝓝 (within I z x y))

theorem LinesAt.term (q : LinesAt U A z) (σ : Matching I) :
    Tendsto (fun a => weight (A a) σ) U (𝓝 (weight (within I z) σ)) := by
  unfold weight
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro x _
  by_cases v : before x (σ.val x)
  · simp only [if_pos v]
    exact q _ _ (σ.property.2 x)
  simp only [if_neg v]
  exact tendsto_const_nhds

theorem LinesAt.limit (q : LinesAt U A z) :
    Tendsto (fun a => wick (A a)) U (𝓝 ((3*z^2)^Fintype.card I)) := by
  rw [← wick_value]
  exact tendsto_finsetSum _ fun σ _ => q.term σ

def Compared (U : Filter α) (W : α → ℂ) (A : α → Lines I) (z : ℂ) :=
  LinesAt U A z ∧ Tendsto (fun a => W a - wick (A a)) U (𝓝 0)

theorem Compared.limit (q : Compared U W A z) :
    Tendsto W U (𝓝 ((3*z^2)^Fintype.card I)) := by
  simpa only [sub_add_cancel,zero_add] using q.2.add q.1.limit

theorem Compared.norm_limit (q : Compared U W A z) :
    Tendsto (fun a => ‖W a‖) U (𝓝 (‖(3:ℂ)*z^2‖^Fintype.card I)) := by
  simpa only [norm_pow] using q.limit.norm

#print axioms LinesAt.term
#print axioms LinesAt.limit
#print axioms Compared.limit
#print axioms Compared.norm_limit

end YMCS.Marked.FiniteLevel.MixedUV
