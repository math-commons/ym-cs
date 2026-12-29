import OffsetWord

/-!
# The sharp exponent as an infimum at one spatial displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia.Offset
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

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

variable {ι : Type} {J : Filter ι} {B₀ : ι → Mesh 1}

def bounds (l : ℕ) (u : Period) :=
  {z : ℝ | ∃ w : Trial, 0 < read l u (word w) 0 ∧ effective (read l u (word w)) 0 = z}

lemma read_vanish (h : Action φ U) (g : Theory l A φ) (p : read l u w₀ 0 ≤ 0) (n : ℕ) :
    read l u w₀ n = 0 := by
  have e := read_norm h g u w₀ 0
  rw [p.antisymm (read_nonneg h g _ _ _),mul_zero,Nat.cast_zero,A.start,
    eq_comm,sq_eq_zero_iff,norm_eq_zero] at e
  have b := read_norm h g u w₀ n
  rw [e,map_zero,norm_zero] at b
  linarith

lemma lower (s : Scalar l r) : Pass l u μ ↔ μ ∈ lowerBounds (bounds l u) := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  obtain ⟨U,h⟩ := action g.products
  constructor
  · rintro b _ ⟨w,p,rfl⟩
    exact ((read_curve h g p).step 0).mpr (b w)
  intro d w
  rcases lt_or_ge 0 (read l u (word w) 0) with p|p
  · exact ((read_curve h g p).step 0).mp (d ⟨w,p,rfl⟩)
  rw [read_vanish h g p 1,read_vanish h g p 0,mul_zero]

theorem glb (s : Scalar l r) (b : Survives l) (a : 0 < ‖flat u‖) :
    IsGLB (bounds l u) (Mass.gap l) := by
  have v := gap_pos s b
  refine ⟨(lower s).mp ((sharp s b a v).mpr le_rfl),?_⟩
  intro μ e
  rcases lt_or_ge 0 μ with p|p
  · exact (sharp s b a p).mp ((lower s).mpr e)
  exact p.trans v.le

theorem close (s : Scalar l r) (b : Survives l) (a : 0 < ‖flat u‖) (p : Mass.gap l < μ) :
    ∃ w : Trial, 0 < read l u (word w) 0 ∧
      Mass.gap l ≤ effective (read l u (word w)) 0 ∧ effective (read l u (word w)) 0 < μ := by
  by_cases y : Mass.gap l ∈ bounds l u
  · obtain ⟨w,q,t⟩ := y
    exact ⟨w,q,t.ge,t.trans_lt p⟩
  obtain ⟨_,⟨w,q,rfl⟩,_,t⟩ := (glb s b a).exists_between' y p
  exact ⟨w,q,(glb s b a).1 ⟨w,q,rfl⟩,t⟩

theorem infimum (s : Scalar l r) (b : Survives l) (a : 0 < ‖flat u‖) :
    sInf (bounds l u) = Mass.gap l := by
  obtain ⟨w,p,_,_⟩ := close s b a (lt_add_one _)
  exact (glb s b a).csInf_eq ⟨_,w,p,rfl⟩

#print axioms read_vanish
#print axioms lower
#print axioms glb
#print axioms close
#print axioms infimum

end YMCS.Marked.InfiniteBox.Inertia.Offset
