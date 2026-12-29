import RayOrthogonal

/-!
# The three off-diagonal clovers have the same vanishing alternative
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

def Off (p : Label) := p.val.1 ≠ p.val.2

lemma off_labels (h : Off p₀) : p₀ = mixed ∨ p₀ = backLabel mixed ∨
    p₀ = backLabel (backLabel mixed) := by
  revert p₀
  unfold Off
  decide

theorem twist_last (l : ℕ) :
    Twist l (backLabel (backLabel mixed)) false mixed true := by
  have a : parity 2 (backLabel (backLabel mixed)) = -1 := by
    unfold parity
    rw [if_neg (by decide)]
  have b : backLabel (backLabel (backLabel mixed)) = mixed := by decide
  have w := twist_of_parity (p₀:=backLabel (backLabel mixed)) l (by rw [a,b,mixed_sign])
  rwa [b] at w

theorem off_tail (s : Scalar l r) (h : Off p₀) : Tendsto (ray l p₀) atTop (𝓝 0) := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rcases off_labels h with e|e|e
  · rw [e]
    exact (twist_mixed l).vanish g s
  · rw [e]
    exact (twist_mixed l).swap.vanish g s
  rw [e]
  exact (twist_last l).vanish g s

lemma to_mixed (s : Scalar l r) (g : Theory l A φ) (h : Off p₀) (a : 0 < t₂)
    (v : 0 < ray l p₀ t₂) : 0 < ray l mixed 1 := by
  rcases off_labels h with e|e|e <;> rw [e] at v
  · exact ray_live g mixed a one_pos v
  · exact (twist_mixed l).alive g s a (.inr v) one_pos
  exact (twist_last l).swap.alive g s a (.inr v) one_pos

theorem off_singular (s : Scalar l r) (h : Off p₀) (v : 0 < ray l mixed 1) :
    Tendsto (ray l p₀) (𝓝[>] 0) atTop := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rcases off_labels h with e|e|e <;> rw [e]
  · exact (twist_mixed l).singular g s one_pos (.inl v)
  · exact (twist_mixed l).swap.singular g s one_pos (.inr v)
  exact (twist_last l).singular g s one_pos (.inr v)

theorem off_iff (s : Scalar l r) (h : Off p₀) (a : 0 < t₂) :
    0 < ray l p₀ t₂ ↔ 0 < ray l mixed 1 := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  refine ⟨to_mixed s g h a,fun v => ?_⟩
  obtain ⟨x,y,e⟩ := ((off_singular s h v).eventually (eventually_gt_atTop 0) |>.and
    self_mem_nhdsWithin).exists
  exact ray_live g p₀ e a y

#print axioms off_labels
#print axioms twist_last
#print axioms off_tail
#print axioms to_mixed
#print axioms off_singular
#print axioms off_iff

end YMCS.Marked.InfiniteBox.Elementary
