import SelectedPhysical

/-!
# Recognition and reconstruction for long-time cluster laws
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

def Model.Realizes (q : Fin n → ℝ) (χ : StateWord → ℂ) : Prop :=
  Probability q ∧ χ = Choice.mixture h.S q ∧
  (∀ x y, ⟪h.words q y,h.words q x⟫_ℂ = reflection χ x y) ∧
  (∀ x, ⟪h.words q empty,h.words q x⟫_ℂ = χ x) ∧
  CommonTime.generates (h.flow q) (h.words q) ∧ Acts (h.words q) (h.flow q).T ∧
  (∀ x, Continuous fun t => (h.flow q).T t x) ∧
  Module.finrank ℂ (fixedSpace (h.flow q)) = Fintype.card (Visible q) ∧
  (UniqueVacuum (h.flow q) (h.words q) ↔ ∃ i, q = point i) ∧
  ∀ μ, Gap F μ → Gap (h.flow q) μ

theorem Model.realizes (a : Probability q) :
    h.Realizes q (Choice.mixture h.S q) :=
  ⟨a,rfl,fun x y => h.inner a y x,h.mean a,h.generates a,h.acts q,h.continuous q,
    h.count q,(h.unique a).trans (atomic a),fun _ => h.gap q⟩

theorem Model.recognize [J.NeBot] (b : Choice.Schedule J B₀ N₀ τ)
    (g : Choice.Converges J (Choice.observations l B₀ τ) χ) :
    ∃! q, h.Realizes q χ := by
  obtain ⟨q,a,rfl⟩ := Choice.Converges.mixture b g h.scalar h.theory h.rep h.S
  exact ⟨q,h.realizes a,fun _ v =>
    Choice.mixture_injective h.scalar h.theory h.rep h.S v.2.1.symm⟩

theorem Model.cluster {κ₀ : Type} {I : Filter κ₀} [I.NeBot]
    {P₀ : κ₀ → Plan 2} {H₀ : κ₀ → ℝ} (b : Choice.Schedule J B₀ N₀ τ)
    (U : Ultrafilter ι) (y : (U:Filter ι) ≤ J)
    (v : FreeLocal I l c₁ P₀ H₀ ξ) (k : Aligned P₀ label I) :
    ∃ χ q, Choice.Converges U (Choice.observations l B₀ τ) χ ∧
      h.Realizes q χ ∧ h.Physical q := by
  obtain ⟨q,a,g⟩ := b.cluster h.scalar h.theory h.rep h.S U y
  exact ⟨_,q,g,h.realizes a,h.physical a v k⟩

#print axioms Model.realizes
#print axioms Model.recognize
#print axioms Model.cluster

end YMCS.Marked.InfiniteBox.Selected
