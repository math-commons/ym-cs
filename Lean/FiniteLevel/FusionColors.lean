import FusionMatching
/-!
# Color choices and the contribution of the within-pair matching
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

abbrev Allowed (σ : Matching I) :=
  {v : SitePair I → Fin 3 // ∀ x, v (base x) = v (base (σ.val x))}

def colors (σ : Matching I) := Fintype.card (Allowed σ)

def direct_colors (I : Type) : Allowed (direct I) ≃ (I → Fin 3) where
  toFun c i := c.val (false,i)
  invFun c := ⟨fun x => c x.2,fun _ => rfl⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    rcases x with ⟨b,i⟩
    cases b
    · rfl
    exact c.property (false,i,false)
  right_inv _ := rfl

lemma color_count (I : Type) [Fintype I] :
    colors (direct I) = 3^Fintype.card I := by
  unfold colors
  rw [Fintype.card_congr (direct_colors I), Fintype.card_fun,Fintype.card_fin]

abbrev Lines (I : Type) := Leg I → Leg I → ℂ

def weight (A : Lines I) (σ : Matching I) : ℂ :=
  (colors σ:ℂ)*∏ x, if before x (σ.val x) then A x (σ.val x) else 1

def wick (A : Lines I) : ℂ := ∑ σ : Matching I, weight A σ
def within (I : Type) (z : ℂ) : Lines I := fun x y => if y = flip x then z else 0

theorem direct_weight (I : Type) [Fintype I] (z : ℂ) :
    weight (within I z) (direct I) = (3*z^2)^Fintype.card I := by
  unfold weight
  rw [color_count,Fintype.prod_prod_type]
  simp only [direct,before_direct,within,if_true]
  simp [mul_pow,pow_two]
  rw [pow_mul,pow_two]

#print axioms color_count
#print axioms direct_weight

end YMCS.Marked.FiniteLevel.MixedUV
