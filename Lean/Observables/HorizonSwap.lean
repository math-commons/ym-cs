import HorizonTail

/-!
# Reversing the displacement and exchanging the two clusters
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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

lemma swap_position (P : Plan m) (D : Plan n) (u : Period) (j : Fin (m+n)) :
    (shift (joined P D u) (-u)).pos j = (joined D P (-u)).pos (finAddFlip j) := by
  induction j using Fin.addCases <;>
    simp [shift,joined,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd]

lemma swap_corr (l : ℕ) (a : Function.Injective (joined P D u).pos) :
    corr l P D u = corr l D P (-u) := by
  have z : Function.Injective (shift (joined P D u) (-u)).pos := fun _ _ e => a (add_right_cancel e)
  have y : Function.Injective (joined D P (-u)).pos := by
    intro i j
    obtain ⟨x,rfl⟩ := (finAddFlip (m:=m) (n:=n)).surjective i
    obtain ⟨w,rfl⟩ := (finAddFlip (m:=m) (n:=n)).surjective j
    rw [← swap_position,← swap_position]
    exact fun e => congrArg finAddFlip (z e)
  rw [corr,plane_translate l a (-u)]
  refine reorder l z y finAddFlip ?_ (swap_position P D u)
  intro j
  induction j using Fin.addCases <;>
    simp [shift,joined,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd]

variable {Z₁ Z₂ : ℂ}

theorem same_both (h : Action φ U) (g : Theory l A φ) (v : 0 < μ)
    (a : Function.Injective P.pos) (d : Function.Injective D.pos)
    (b : Tail μ (corr l P D) 0 Z₁) (c : Tail μ (corr l D P) 1 Z₂) :
    Z₁ = Z₂ := by
  let f : ℝ → Period := fun t => ![t,-t,0]
  have u : Tendsto (fun t => f t 0) atTop atTop := tendsto_id
  have j : Tendsto (fun t => (-f t) 1) atTop atTop := by
    simp [f]
    exact tendsto_id
  obtain ⟨_,_,_,m,_,_,_,w⟩ := picture h g a d 0
  refine tendsto_nhds_unique ((b.limit (γ:=f) v u).congr' ?_)
    (c.limit (γ:=fun t => -f t) v j)
  filter_upwards [u.eventually (eventually_ge_atTop m)] with t e
  exact swap_corr l (w _ e).1

#print axioms swap_position
#print axioms swap_corr
#print axioms same_both

end YMCS.Marked.InfiniteBox.Space
