import RayMotion

/-!
# A vertical norm decrement controls changes in each horizontal overlap
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

theorem overlap_loss (g : Theory l A φ) (p : Label) (b : Bool) (x : ℝ)
    (h : 0 < t₂) (j : t₂ ≤ t₃) :
    |overlap l p b x t₃ - overlap l p b x t₂| ≤ ray l p t₂ - ray l p t₃ := by
  let t : ℝ≥0 := ⟨t₃-t₂,sub_nonneg.mpr j⟩
  have f (y : ℝ) : A.T t (φ (seated p b y h)) = φ (seated p b y (h.trans_le j)) :=
    seated_move g p b y h j
  have z (v : E) := pow_le_pow_left₀ (norm_nonneg _) (A.contract t v) 2
  have a := z (φ (seated p b 0 h) + φ (seated p b x h))
  have c := z (φ (seated p b 0 h) - φ (seated p b x h))
  rw [map_add,f,f,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ)] at a
  rw [map_sub,f,f,norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)] at c
  simp only [← ray_eq g,← overlap_eq g,sub_zero,RCLike.re_to_complex] at a c
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms overlap_loss

end YMCS.Marked.InfiniteBox.Elementary
