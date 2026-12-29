import SelectedLimit

/-!
# Invariance of pair profiles under common spatial translations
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

open Space (travel flat Action)
variable {U₀ : Period → E →L[ℂ] E} {γ₀ : ι → Period}

include h in
lemma Model.shift_proj (a : Action ψ U₀) (u : Period) (x : E) :
    vacuumPart F (U₀ u x) = vacuumPart F x := by
  have k (y : E) (b : invariant F y) :
      ⟪y,vacuumPart F (U₀ u x) - vacuumPart F x⟫_ℂ = 0 := by
    have v := Space.vac_rest F (U₀ u x) y b
    have w := Space.vac_rest F x y b
    rw [_root_.inner_sub_right,sub_eq_zero] at v w
    have e := a.inner h.theory.products u y x
    rw [Space.stationary h.scalar a h.theory y b u] at e
    rw [_root_.inner_sub_right,← v,← w,e,sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  apply k
  intro t
  rw [map_sub,Space.vac_fixed _ _ t,Space.vac_fixed _ _ t]

omit [CompleteSpace E] in
lemma move_shift (P : Plan m) (t : ℝ) (u : Period) :
    move (shift P u) t = shift (move P t) u := by
  unfold move shift
  congr 1
  funext j k
  ring

include h in
lemma Model.slide (a : Action ψ U₀) (u : Period) (x y : StateWord) :
    profile F ψ (travel x u) (travel y u) = profile F ψ x y := by
  obtain ⟨c,p,d⟩ := Multiples.room y
  have k : FourStrip.Short c (travel y u) := by
    intro i
    simpa [Space.travel,shift,Space.flat] using d i
  have b : FourStrip.panel p (travel x u) k 0 = travel (FourStrip.panel p x d 0) u := by
    simp only [FourStrip.panel,Space.travel,NNReal.coe_zero,move_zero,Space.match_pair,move_shift]
  rw [Multiples.profile_band h.theory p _ k,Multiples.profile_band h.theory p x d,
    FourStrip.band,FourStrip.band,b,← a.2,h.shift_proj a]
  rfl

#print axioms Model.shift_proj
#print axioms move_shift
#print axioms Model.slide

end YMCS.Marked.InfiniteBox.Selected
