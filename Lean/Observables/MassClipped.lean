import MassLimit

/-!
# Bound the influence of untested trial words independently of the mesh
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

def clipped (j : ℕ) (x : ℝ) := min (cushion j) (max 0 x)

def ceilingOf (f : ℕ → ℝ) := ⨆ j, clipped j (f j)

lemma clipped_nn (j : ℕ) (x : ℝ) : 0 ≤ clipped j x :=
  le_min (cushion_pos _).le (le_max_left _ _)

lemma clipped_pos (j : ℕ) (x : ℝ) : 0 < clipped j x ↔ 0 < x := by
  simp [clipped,cushion_pos]

lemma clipped_limit {ι : Type*} {J : Filter ι} {a : ι → ℝ} {b : ℝ} (j : ℕ)
    (h : Tendsto a J (𝓝 b)) : Tendsto (fun i => clipped j (a i)) J (𝓝 (clipped j b)) :=
  tendsto_const_nhds.min (tendsto_const_nhds.max h)

lemma ceiling_bdd (f : ℕ → ℝ) : BddAbove (Set.range (fun j => clipped j (f j))) := by
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  refine le_trans (min_le_left _ _) ?_
  rw [cushion,div_le_iff₀ (by positivity)]
  simp

lemma le_ceiling (f : ℕ → ℝ) (j : ℕ) : clipped j (f j) ≤ ceilingOf f :=
  le_ciSup (ceiling_bdd f) j

lemma ceiling_nn (f : ℕ → ℝ) : 0 ≤ ceilingOf f :=
  (clipped_nn _ _).trans (le_ceiling f 0)

theorem ceiling_pos (f : ℕ → ℝ) : 0 < ceilingOf f ↔ ∃ j, 0 < f j := by
  constructor
  · intro a
    by_contra! b
    have d : ceilingOf f ≤ 0 := ciSup_le fun j =>
      le_of_not_gt fun y => (b j).not_gt ((clipped_pos _ _).mp y)
    exact a.not_ge d
  rintro ⟨j,h⟩
  exact ((clipped_pos _ _).mpr h).trans_le (le_ceiling f j)

#print axioms clipped_nn
#print axioms clipped_pos
#print axioms clipped_limit
#print axioms ceiling_bdd
#print axioms le_ceiling
#print axioms ceiling_nn
#print axioms ceiling_pos

end YMCS.Marked.InfiniteBox.Mass
