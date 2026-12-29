import SelectedMixing

/-!
# Exponential time clustering to the sector average uniformly in spatial displacement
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

def Model.remainder (q : Fin n → ℝ) (x : StateWord) :=
  h.words q x - vacuumPart (h.flow q) (h.words q x)

lemma Model.error (a : Action ψ U₀) (g : Gap (h.flow q) μ) (u : Period)
    (x y : h.keep q) (t : ℝ≥0) :
    ‖⟪y,(h.flow q).T t (h.spatial q a u x)⟫_ℂ-⟪y,vacuumPart (h.flow q) x⟫_ℂ‖ ≤
      ‖y-vacuumPart (h.flow q) y‖ * (exp (-(t:ℝ)*μ)*‖x-vacuumPart (h.flow q) x‖) := by
  let w := (h.flow q).T t (h.spatial q a u x) - vacuumPart (h.flow q) x
  have f : w = h.spatial q a u ((h.flow q).T t x - vacuumPart (h.flow q) x) := by
    rw [map_sub,h.rigid q a _ (Space.vac_fixed _ _)]
    exact congrArg (· - vacuumPart (h.flow q) x)
      (Subtype.ext (a.time h.theory u t x.val).symm)
  have b : ‖w‖ ≤ exp (-(t:ℝ)*μ)*‖x-vacuumPart (h.flow q) x‖ := by
    rw [f]
    exact ((h.action q a).bound _ _).trans (Space.vac_decay g x t)
  have k : ⟪vacuumPart (h.flow q) y,w⟫_ℂ = 0 := by
    rw [f,map_sub,h.rigid q a _ (Space.vac_fixed _ _)]
    have e : ∀ z : h.keep q,
        ⟪vacuumPart (h.flow q) y,h.spatial q a u z⟫_ℂ =
          ⟪vacuumPart (h.flow q) y,z⟫_ℂ := by
      intro z
      have d := a.inner h.theory.products u (vacuumPart (h.flow q) y).val z.val
      rw [Space.stationary h.scalar a h.theory _ ((h.fixed _).mp (Space.vac_fixed _ _))] at d
      exact d
    rw [_root_.inner_sub_right,e,← (h.flow q).symm,Space.vac_fixed,← _root_.inner_sub_right]
    exact Space.vac_rest _ _ _ (Space.vac_fixed _ _)
  rw [← _root_.inner_sub_right]
  change ‖⟪y,w⟫_ℂ‖ ≤ _
  have c := norm_inner_le_norm (𝕜:=ℂ) (y-vacuumPart (h.flow q) y) w
  rw [_root_.inner_sub_left,k,sub_zero] at c
  exact c.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

theorem Model.time_bound (a : Probability q) (g : Gap (h.flow q) μ)
    (x y : StateWord) (t : ℝ≥0) (u : Period) :
    ‖reflection (Choice.mixture h.S q) (advance (travel x u) t) y - h.limit q x y‖ ≤
      ‖h.remainder q y‖ * (exp (-(t:ℝ)*μ)*‖h.remainder q x‖) := by
  obtain ⟨U,k⟩ := Space.action h.theory.products
  have v := h.error k g u (h.words q x) (h.words q y) t
  rw [(h.action q k).2,(h.acts q).2,h.inner a,h.fixed_inner a] at v
  exact v

#print axioms Model.error
#print axioms Model.time_bound

end YMCS.Marked.InfiniteBox.Selected
