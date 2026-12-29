import SelectedEdge

/-!
# The selected mass equals the least mass among its retained active sectors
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

theorem Model.include_mass (b : ∀ i, q i ≠ 0 → q₂ i ≠ 0) (u : Active (h.flow q)) :
    Active (h.flow q₂) ∧ h.mass q₂ ≤ h.mass q := by
  obtain ⟨i,v,k⟩ := h.active.mp u
  have a := (h.active (q:=q₂)).mpr ⟨i,b i v,k⟩
  exact ⟨a,(h.best u).2.2 _ (h.gaps.mpr fun j d =>
    (h.gaps.mp (h.best a).2.1) j (b j d))⟩

theorem Model.detect (p : 0 < μ) (v : SpectralPair.Approx (h.flow q) 1 (SpectralPair.value 1 μ)) :
    Active (h.flow q) ∧ h.mass q ≤ μ := by
  obtain ⟨a,b⟩ := SpectralPair.range one_pos p
  obtain ⟨x,g,c,_⟩ := SpectralPair.exciting a.le b v 1 one_pos
  have y : Active (h.flow q) := ⟨x,g,fun z => by rw [z,norm_zero] at c;exact zero_ne_one c⟩
  refine ⟨y,le_of_not_gt fun j => ?_⟩
  have k : SpectralPair.value 1 (h.mass q) < SpectralPair.value 1 μ := by
    simp [SpectralPair.value,j]
  obtain ⟨w,f,u,r⟩ := SpectralPair.exciting a.le b v _ (sub_pos.mpr k)
  have l := (h.best y).2.1 w f 1
  rw [u,mul_one] at l
  have e := norm_sub_norm_le ((SpectralPair.value 1 μ:ℂ) • w) ((h.flow q).T 1 w)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,u,mul_one,norm_sub_rev] at e
  change _ ≤ SpectralPair.value 1 (h.mass q) at l
  exact (sub_le_sub_left l _).not_gt ((e.trans_lt r) : _ < _)

theorem Model.minimum (u : Active (h.flow q)) :
    ∃ i, q i ≠ 0 ∧ Active (h.flow (point i)) ∧ h.mass q = h.mass (point i) := by
  obtain ⟨i,b,c⟩ := h.spectrum.mp (h.edge u one_pos)
  obtain ⟨a,k⟩ := h.detect (q:=point i) (h.best u).1
    (h.spectrum.mpr ⟨i,by simp [point],c⟩)
  have w (j) (d : point i j ≠ 0) : q j ≠ 0 := by
    by_cases e : j = i
    · rwa [e]
    exact (d (if_neg e)).elim
  exact ⟨i,b,a,le_antisymm (h.include_mass w a).2 k⟩

#print axioms Model.include_mass
#print axioms Model.detect
#print axioms Model.minimum

end YMCS.Marked.InfiniteBox.Selected
