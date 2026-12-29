import SelectedMatch

/-!
# One local pair controls every sector selection
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Selected
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

variable [CompleteSpace E]
open Choice (Probability character mixture reflection)
open CommonTime (Gap excited Active)

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

variable {q : Fin n → ℝ} {u₀ v₀ : Fin n → ℂ} {x₀ y₀ : E} {t₀ : ℝ≥0}

variable (h : Model l r n F ψ R₀)

open SpectralPair (deviation Essential)
variable {α : ℝ}

open Space (travel flat Action)
variable {U₀ : Period → E →L[ℂ] E} {γ₀ : ι → Period}

open FiniteRead.Fusion (normalPair Aligned High)
open FiniteRead.Fusion.Free (Span FreeLocal)
open FiniteRead.Fusion.Strong (word fusion)
variable {G₀ : ι → Plan m} {D₁ : ι → ℝ} {c₁ : Span} {ξ : ℂ} {q₁ : ι → Fin n → ℝ}

open Elementary (upright clock_two)
variable {W₀ : ι → Plan 2} {label : Label} {τ₀ : ℝ} {b₀ : Period}
variable {q₂ : Fin n → ℝ}
open SpectralPair (value)

theorem build (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) :
    ∃ (d n : ℕ) (R : E →L[ℂ] E →L[ℂ] E) (h : Model l r n F ψ R) (k : Fin n → ℕ),
      (∀ j, Scalar l j ↔ d ≤ j) ∧ Module.finrank ℂ (fixedSpace F) = n ∧
      1 ≤ n ∧ n ≤ d ∧ d ≤ r ∧ (∑ i, k i) = d ∧
      ∀ i, 0 < k i ∧ h.S.weight i = (k i : ℝ) / d := by
  obtain ⟨d,R,n,S,k,j,e,a,b,c,g,w,p,_⟩ := Quantized.exact_rank s t
  exact ⟨d,n,R,⟨s,t,e,S⟩,k,j,a,b,c,g,w,p⟩

def Model.Physical (q : Fin n → ℝ) : Prop :=
  Active (h.flow q) ∧ 0 < Mass.gap l ∧ Mass.gap l ≤ h.mass q ∧
  Gap (h.flow q) (h.mass q) ∧ (∀ u, Gap (h.flow q) u → u ≤ h.mass q) ∧
  (∃ i, q i ≠ 0 ∧ Active (h.flow (point i)) ∧ h.mass q = h.mass (point i)) ∧
  (h.mass q = Mass.gap l ↔ ∃ i, q i ≠ 0 ∧ h.S.Occurs i 1 (value 1 (Mass.gap l))) ∧
  ∀ t : ℝ≥0, 0 < t → Essential (h.flow q) t 0 ∧
    ∀ m : ℕ, 0 < m → Essential (h.flow q) t (value t (m*h.mass q))

theorem Model.physical [J.NeBot] (a : Probability q) (v : FreeLocal J l c₁ W₀ D₁ ξ)
    (b : Aligned W₀ label J) : h.Physical q := by
  obtain ⟨x,y,z,_⟩ := h.high a v b 1 one_pos 1 one_pos
  have u : Active (h.flow q) := ⟨x,y,norm_ne_zero_iff.mp (z.trans_ne one_ne_zero)⟩
  have s := v.active h.scalar
  exact ⟨u,Mass.gap_pos h.scalar s,h.lower u s,(h.best u).2.1,(h.best u).2.2,h.minimum u,
    ⟨fun a => (h.same s).mp ⟨u,a⟩,fun d => ((h.same s).mpr d).2⟩,
    fun _ i => ⟨(h.zero i).mpr u,fun _ d => h.multiples u i d⟩⟩

#print axioms build
#print axioms Model.physical

end YMCS.Marked.InfiniteBox.Selected
