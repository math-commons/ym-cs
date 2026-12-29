import MassWords

/-!
# The largest common decay exponent is an infimum of five-reading bounds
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

def reading (l : ℕ) (x : StateWord) := effective (curvature l x) 0

def bounds (l : ℕ) := {m : ℝ | ∃ x : StateWord, 0 < curvature l x 0 ∧ reading l x = m}

def gap (l : ℕ) := sInf (bounds l)

lemma inhabited (h : Survives l) : (bounds l).Nonempty := by
  obtain ⟨x,v⟩ := h
  exact ⟨_,x,v,rfl⟩

theorem lower_iff (s : Scalar l r) : Decay l μ ↔ ∀ b ∈ bounds l, μ ≤ b := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [step_iff s]
  constructor
  · rintro d _ ⟨x,h,rfl⟩
    exact ((word_curve g h).step 0).mpr (d x)
  intro v x
  by_cases b : 0 < curvature l x 0
  · exact ((word_curve g b).step 0).mp (v _ ⟨x,b,rfl⟩)
  have u := le_of_not_gt (fun h => b ((live_iff s x).mpr h))
  exact u.trans (mul_nonneg (sq_nonneg _) (by rw [at_zero G g.products g.shifts];positivity))

lemma lower_bdd (s : Scalar l r) : BddBelow (bounds l) := by
  obtain ⟨μ,_,a⟩ := scalar_decay s
  exact ⟨μ,(lower_iff s).mp a⟩

theorem threshold (s : Scalar l r) (h : Survives l) : Decay l μ ↔ μ ≤ gap l :=
  (lower_iff s).trans ⟨fun a => le_csInf (inhabited h) a,
    fun b _ x => b.trans (csInf_le (lower_bdd s) x)⟩

theorem gap_pos (s : Scalar l r) (h : Survives l) : 0 < gap l := by
  obtain ⟨μ,p,a⟩ := scalar_decay s
  exact p.trans_le ((threshold s h).mp a)

theorem exact_gap (s : Scalar l r) (h : Survives l) (g : Theory l A φ) :
    0 < gap l ∧ Gap A (gap l) ∧ ∀ ν, Gap A ν → ν ≤ gap l := by
  have p := gap_pos s h
  refine ⟨p,(g.gap _ p).mpr ((threshold s h).mpr le_rfl),fun ν v => ?_⟩
  rcases le_or_gt ν 0 with e|e
  · exact e.trans p.le
  exact (threshold s h).mp ((g.gap _ e).mp v)

#print axioms inhabited
#print axioms lower_iff
#print axioms lower_bdd
#print axioms threshold
#print axioms gap_pos
#print axioms exact_gap

end YMCS.Marked.InfiniteBox.Mass
