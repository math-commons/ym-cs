import ThreeMassPlateau

/-!
# Upper bounds from individual drops and their exact infimum
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

def dropBounds (l : ℕ) :=
  {z : ℝ | ∃ w : Trial, 0 < slope l (word w) 0 ∧ effective (slope l (word w)) 0 = z}

theorem drop_lower (s : Scalar l r) :
    Three l μ ↔ μ ∈ lowerBounds (dropBounds l) := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  constructor
  · rintro b _ ⟨w,p,rfl⟩
    exact ((slope_curve g _ p).step 0).mpr (b w)
  intro d w
  rcases lt_or_ge 0 (slope l (word w) 0) with p|p
  · exact ((slope_curve g _ p).step 0).mp (d ⟨w,p,rfl⟩)
  rw [slope_zero g _ p 1,slope_zero g _ p 0,mul_zero]

theorem drop_glb (s : Scalar l r) (h : Survives l) :
    IsGLB (dropBounds l) (gap l) := by
  have v := gap_pos s h
  refine ⟨(drop_lower s).mp ((three_iff s v).mpr ((threshold s h).mpr le_rfl)),?_⟩
  intro μ b
  exact (threshold s h).mp (Three.decay s ((drop_lower s).mpr b))

theorem drop_close (s : Scalar l r) (h : Survives l) (v : gap l < μ) :
    ∃ w : Trial, 0 < slope l (word w) 0 ∧
      gap l ≤ effective (slope l (word w)) 0 ∧ effective (slope l (word w)) 0 < μ := by
  by_cases y : gap l ∈ dropBounds l
  · obtain ⟨w,q,t⟩ := y
    exact ⟨w,q,t.ge,t.trans_lt v⟩
  obtain ⟨_,⟨w,q,rfl⟩,_,t⟩ := (drop_glb s h).exists_between' y v
  exact ⟨w,q,(drop_glb s h).1 ⟨w,q,rfl⟩,t⟩

theorem drop_infimum (s : Scalar l r) (h : Survives l) :
    sInf (dropBounds l) = gap l := by
  obtain ⟨w,a,_,_⟩ := drop_close s h (lt_add_one _)
  exact (drop_glb s h).csInf_eq ⟨_,w,a,rfl⟩

#print axioms drop_lower
#print axioms drop_glb
#print axioms drop_close
#print axioms drop_infimum

end YMCS.Marked.InfiniteBox.Mass
