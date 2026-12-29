import SelectedSharp

/-!
# Transfer spectrum of the restricted theory is the union on its support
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
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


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

def Model.separated (i : Fin n) (t : ℝ≥0) (α ε : ℝ) :=
  ∀ x, ε * ‖h.S.proj i x‖ ≤ ‖h.S.proj i (deviation F t α x)‖

lemma Model.eventually_separated (b : ¬h.S.Occurs j t₀ α) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), h.separated j t₀ α ε := by
  unfold Sectors.Occurs at b
  push Not at b
  obtain ⟨δ,z,w⟩ := b
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds z)] with ε b
  intro x
  apply (mul_le_mul_of_nonneg_right (show ε ≤ δ from le_of_lt b) (norm_nonneg _)).trans
  by_contra! a
  have c : ‖deviation F t₀ α (h.S.proj j x)‖ < δ * ‖h.S.proj j (h.S.proj j x)‖ := by
    rw [h.S.sq h.scalar h.theory h.rep,SpectralPair.deviation,h.S.comm_time h.theory h.rep,
      ← map_smul,← map_sub]
    exact a
  obtain ⟨y,u,v,g⟩ := h.S.normalize h.scalar h.theory h.rep _ c
  exact (w y u v).not_gt g

theorem Model.spectrum :
    SpectralPair.Approx (h.flow q) t₀ α ↔ ∃ i, q i ≠ 0 ∧ h.S.Occurs i t₀ α := by
  constructor
  · intro a
    by_contra! b
    have v : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, q i ≠ 0 → h.separated i t₀ α ε := by
      apply eventually_all.mpr
      intro i
      by_cases c : q i = 0
      · exact Eventually.of_forall fun _ u => (u c).elim
      exact (h.eventually_separated (b i c)).mono fun _ d _ => d
    obtain ⟨ε,w,z⟩ := (v.and self_mem_nhdsWithin).exists
    have p : 0 < ε := z
    obtain ⟨x,u,f⟩ := a ε p
    have g : ‖x.val‖ ≤ ε⁻¹ * ‖deviation F t₀ α x.val‖ := by
      apply h.combine (inv_pos.mpr p).le
      intro i
      rw [le_inv_mul_iff₀ p]
      by_cases c : q i = 0
      · rw [x.property i c,norm_zero,mul_zero]
        exact norm_nonneg _
      exact w i c x
    rw [le_inv_mul_iff₀ p,show ‖x.val‖ = 1 from u,mul_one] at g
    exact g.not_gt f
  rintro ⟨i,a,b⟩ ε p
  obtain ⟨x,c,d,e⟩ := b ε p
  exact ⟨⟨x,h.retained a d⟩,c,e⟩

#print axioms Model.eventually_separated
#print axioms Model.spectrum

end YMCS.Marked.InfiniteBox.Selected
