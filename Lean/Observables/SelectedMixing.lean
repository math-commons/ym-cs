import SelectedAction

/-!
# Spatial mixing in the selected representation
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

lemma Model.reduce (x : h.keep q) :
    (vacuumPart (h.flow q) x).val = vacuumPart F x.val := by
  have a := Space.vac_null ((h.excited _).mp (Space.vac_rest (h.flow q) x))
  rw [Submodule.coe_sub,map_sub,
    (Space.vac_proj _ _).mpr ((h.fixed _).mp (Space.vac_fixed _ _)),sub_eq_zero] at a
  exact a.symm

lemma Model.rigid (q : Fin n → ℝ) (a : Action ψ U₀) :
    Space.Rigid (h.flow q) (h.spatial q a) :=
  fun x b u => Subtype.ext (Space.stationary h.scalar a h.theory _ ((h.fixed x).mp b) u)

lemma Model.mixing (a : Action ψ U₀) (b : Tendsto (fun i => ‖flat (γ₀ i)‖) J atTop)
    (x y : h.keep q) :
    Tendsto (fun i => ⟪y,h.spatial q a (γ₀ i) x⟫_ℂ) J
      (𝓝 ⟪y,vacuumPart (h.flow q) x⟫_ℂ) := by
  change Tendsto _ _ (𝓝 ⟪y.val,(vacuumPart (h.flow q) x).val⟫_ℂ)
  rw [h.reduce]
  exact Space.mixing h.scalar a h.theory b x.val y.val

theorem Model.space_limit (a : Probability q) (b : Tendsto (fun i => ‖flat (γ₀ i)‖) J atTop)
    (x y : StateWord) :
    Tendsto (fun i => reflection (Choice.mixture h.S q) (travel x (γ₀ i)) y) J
      (𝓝 (h.limit q x y)) := by
  obtain ⟨U,k⟩ := Space.action h.theory.products
  rw [← h.fixed_inner a]
  exact (h.mixing k b (h.words q x) (h.words q y)).congr fun i => by
    rw [(h.action q k).2,h.inner a]

#print axioms Model.reduce
#print axioms Model.rigid
#print axioms Model.mixing
#print axioms Model.space_limit

end YMCS.Marked.InfiniteBox.Selected
