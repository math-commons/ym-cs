import DiagonalCubes

/-!
# A simultaneous limit on actual signed cubic lattices
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}
variable {ι : Type*} {φ : Filter ι} {D₀ : ι → Period} {Y₀ : ι → Locations m}
variable {o : Observation 1 m} {J : ι → ℕ} {O : ι → Observation 1 m}
variable {ε : ℝ} {X₀ : Samples m}
variable {δ η : ℕ → ℝ}

def CubicLimit (l : ℕ) :=
  ∃ J : ℕ → ℕ, ∀ B : ℕ → ℕ, (∀ᶠ n in atTop, J n ≤ B n) →
    ∀ {m : ℕ} (p : Fin m → Label) (Y : ℕ → Locations m) (ξ : Locations m),
      Function.Injective ξ → Tendsto Y atTop (𝓝 ξ) →
      Tendsto (fun n => Torus.reading 1 l p (roundedObservation (exactCube n (B n)) (Y n)))
        atTop (𝓝 (plane l ⟨p,ξ⟩))

theorem cubic_limit (s : Scalar l r) : CubicLimit l := by
  obtain ⟨δ,d⟩ := choose_spacing l (fun n : ℕ => exp_pos (-(n:ℝ)))
  obtain ⟨J,b⟩ := exact_cutoff d.pos
  refine ⟨J,?_⟩
  intro B q m p Y ξ h t
  exact d.rounded s p (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    (q.mono fun n u => b n (B n) u) (exact_comparable B) h t

open Five.Exterior.Slab

theorem trials_plane {R : ℝ} (u : 0 < R) (t : AlongTime.Trials 1 l R) :
    (∃ d α, Ranked l d α) ∧ CubicLimit l ∧
      ∀ {m : ℕ} (p : Fin m → Label) (ξ : Locations m), Function.Injective ξ →
        ContinuousAt (fun y => plane l ⟨p,y⟩) ξ := by
  obtain ⟨d,α,a⟩ := t.clovers u
  obtain ⟨Z₀,z,f,w⟩ := a.2.2.1
  have s : Scalar l d :=
    ⟨_,_,d,_,f,a.1,le_rfl,half_pos a.2.1,w _ (half_pos a.2.1) (half_lt_self a.2.1)⟩
  exact ⟨⟨d,α,a⟩,cubic_limit s,fun p _ h => plane_continuous s p h⟩

#print axioms cubic_limit
#print axioms trials_plane

end YMCS.Marked.InfiniteBox
