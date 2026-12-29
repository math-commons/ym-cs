import MassClipped

/-!
# Let the number of trials increase at any speed while the data converge pointwise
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

def scan (n : ℕ) (f : ℕ → ℝ) := highest (fun j => clipped j (f j)) n

theorem scan_limit {ι : Type*} {J : Filter ι} {N : ι → ℕ} {a : ι → ℕ → ℝ}
    (v : Tendsto N J atTop) (h : ∀ j, Tendsto (fun i => a i j) J (𝓝 (f j))) :
    Tendsto (fun i => scan (N i) (a i)) J (𝓝 (ceilingOf f)) := by
  apply tendsto_order.2
  constructor
  · intro B b
    have z : ∃ j, B < clipped j (f j) := by
      by_contra! e
      exact b.not_ge (ciSup_le e)
    obtain ⟨j,e⟩ := z
    filter_upwards [v.eventually (eventually_ge_atTop j),(clipped_limit j (h j)).eventually
      (lt_mem_nhds e)] with i m y
    exact y.trans_le (le_highest (fun k => clipped k (a i k)) m)
  intro B b
  have p := (ceiling_nn _).trans_lt b
  obtain ⟨k,t⟩ := eventually_atTop.mp (cushion_zero.eventually (gt_mem_nhds p))
  have y : ∀ᶠ i in J, ∀ j ∈ range k, clipped j (a i j) < B :=
    (eventually_all_finset _).mpr fun j _ =>
      (clipped_limit j (h j)).eventually (gt_mem_nhds ((le_ceiling f j).trans_lt b))
  filter_upwards [y] with i e
  have w (j : ℕ) : clipped j (a i j) < B := by
    rcases lt_or_ge j k with u|u
    · exact e j (mem_range.mpr u)
    exact (min_le_left _ _).trans_lt (t j u)
  have r (n : ℕ) : highest (fun j => clipped j (a i j)) n < B := by
    induction n with
    | zero => exact w 0
    | succ n ih => exact max_lt ih (w _)
  exact r (N i)

theorem truncation (f : ℕ → ℝ) (n : ℕ) :
    scan n f ≤ ceilingOf f ∧ ceilingOf f ≤ max (scan n f) (cushion (n+1)) := by
  refine ⟨highest_le (fun j _ => le_ceiling f j), ciSup_le fun j => ?_⟩
  rcases le_or_gt j n with a|a
  · exact le_max_of_le_left (le_highest (fun k => clipped k (f k)) a)
  apply le_max_of_le_right
  refine (min_le_left _ _).trans ?_
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr a) _)

#print axioms scan_limit
#print axioms truncation

end YMCS.Marked.InfiniteBox.Mass
