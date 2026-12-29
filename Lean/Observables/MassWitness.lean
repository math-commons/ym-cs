import MassThreshold

/-!
# A failure at any proposed rate and the limiting energies of individual words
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

def excess (l : ℕ) (μ : ℝ) (x : StateWord) :=
  curvature l x 1 - exp (-μ)^2 * curvature l x 0

theorem failure_iff (s : Scalar l r) (h : Survives l) :
    gap l < μ ↔ ∃ x, 0 < excess l μ x := by
  rw [← not_le,← threshold s h,step_iff s,Step,not_forall]
  exact exists_congr fun x => by rw [not_le,excess,sub_pos]

theorem witness (s : Scalar l r) (x : StateWord) :
    0 < excess l μ x ↔ 0 < curvature l x 0 ∧ reading l x < μ := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [excess,sub_pos]
  by_cases a : 0 < curvature l x 0
  · rw [and_iff_right a,reading,← not_le,← not_le,(word_curve g a).step 0]
  have b := le_of_not_gt (fun y => a ((live_iff s x).mpr y))
  have d := mul_nonneg (sq_nonneg (exp (-μ))) (show 0 ≤ curvature l x 0 by
    rw [at_zero G g.products g.shifts];positivity)
  simp only [not_lt.mpr (b.trans d),a,false_and]

lemma word_bound (s : Scalar l r) (h : Survives l) (x : StateWord) :
    BoundedAt (curvature l x) (gap l) :=
  ⟨_,(threshold s h).mpr le_rfl x⟩

theorem word_limit (s : Scalar l r) (h : Survives l) (u : 0 < curvature l w₀ 0) :
    gap l ≤ edge (curvature l w₀) ∧ Antitone (effective (curvature l w₀)) ∧
    Tendsto (effective (curvature l w₀)) atTop (𝓝 (edge (curvature l w₀))) ∧
    ∀ ν, BoundedAt (curvature l w₀) ν ↔ ν ≤ edge (curvature l w₀) := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  have q := word_curve g u
  have b := word_bound s h w₀
  exact ⟨(q.optimal b).mp b,q.decreases,q.converges b,fun _ => q.optimal b⟩

#print axioms failure_iff
#print axioms witness
#print axioms word_bound
#print axioms word_limit

end YMCS.Marked.InfiniteBox.Mass
