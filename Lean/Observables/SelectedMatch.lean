import SelectedMinimum

/-!
# An exact test for retaining the original plane mass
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

theorem Model.same (u : Survives l) :
    Active (h.flow q) ∧ h.mass q = Mass.gap l ↔
      ∃ i, q i ≠ 0 ∧ h.S.Occurs i 1 (SpectralPair.value 1 (Mass.gap l)) := by
  constructor
  · rintro ⟨v,k⟩
    rw [← k]
    exact h.spectrum.mp (h.edge v one_pos)
  intro b
  obtain ⟨a,c⟩ := h.detect (Mass.gap_pos h.scalar u) (h.spectrum.mpr b)
  exact ⟨a,le_antisymm c (h.lower a u)⟩

theorem Model.all (u : Survives l) (v : ∀ i, q i ≠ 0) :
    Active (h.flow q) ∧ h.mass q = Mass.gap l := by
  obtain ⟨i,a⟩ := (h.S.spectral_union h.scalar h.theory h.rep).mp
    (SpectralPair.edge h.scalar h.theory u one_pos)
  exact (h.same u).mpr ⟨i,v i,a⟩

theorem Model.zero (i : 0 < t₀) :
    Essential (h.flow q) t₀ 0 ↔ Active (h.flow q) := by
  constructor
  · intro u
    obtain ⟨x,d,b,_,_⟩ := u 0 isCompactOperator_zero 1 one_pos
    exact ⟨x,d,norm_ne_zero_iff.mp (b.trans_ne one_ne_zero)⟩
  intro u
  rw [h.essential le_rfl zero_lt_one,← h.spectrum]
  intro ε p
  obtain ⟨a,b⟩ := SpectralPair.range i (h.best u).1
  obtain ⟨n,o,d⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one a.le b).eventually
      (gt_mem_nhds (half_pos p)))).exists
  obtain ⟨x,y,k⟩ := h.powers (h.edge u i) o (ε/2) (half_pos p)
  have j := norm_le_norm_sub_add ((h.flow q).T t₀ x)
    ((((SpectralPair.value t₀ (h.mass q))^n:ℝ):ℂ) • x)
  rw [norm_smul,y,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos a _)] at j
  refine ⟨x,y,?_⟩
  rw [SpectralPair.deviation,Complex.ofReal_zero,zero_smul,sub_zero]
  exact j.trans_lt ((add_lt_add k d).trans_eq (add_halves _))

#print axioms Model.same
#print axioms Model.all
#print axioms Model.zero

end YMCS.Marked.InfiniteBox.Selected
