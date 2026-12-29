import SelectedUnit

/-!
# Excited states and the transfer gap on the retained sum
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

lemma Model.fixed (x : h.keep q) : invariant (h.flow q) x ↔ invariant F x.val :=
  ⟨fun y s => congrArg Subtype.val (y s),fun y s => Subtype.ext (y s)⟩

lemma Model.stationary (a : invariant F y₀) (i : Fin n) : invariant F (h.S.proj i y₀) := by
  intro t
  rw [h.S.comm_time h.theory h.rep,a t]

lemma Model.orthogonal (a : excited F x₀) (i : Fin n) : excited F (h.S.proj i x₀) := by
  intro y b
  rw [← h.S.symmetric h.scalar h.theory h.rep]
  exact a _ (h.stationary b i)

lemma Model.excited (x : h.keep q) : excited (h.flow q) x ↔ excited F x.val := by
  refine ⟨fun a y b => ?_,fun a z b => a z.val ((h.fixed z).mp b)⟩
  rw [← h.S.resolve h.rep h.theory y,sum_inner]
  apply sum_eq_zero
  intro i _
  by_cases c : q i = 0
  · rw [h.S.symmetric h.scalar h.theory h.rep,x.property i c,inner_zero_right]
  exact a ⟨_,h.mem c y⟩ ((h.fixed _).mpr (h.stationary b i))

theorem Model.gap (q : Fin n → ℝ) (g : Gap F μ) : Gap (h.flow q) μ :=
  fun x a t => g x.val ((h.excited x).mp a) t

theorem Model.decay (q : Fin n → ℝ) (a : 0 < μ) (g : Decay l μ) : Gap (h.flow q) μ :=
  h.gap q ((h.theory.gap μ a).mpr g)

#print axioms Model.fixed
#print axioms Model.stationary
#print axioms Model.orthogonal
#print axioms Model.excited
#print axioms Model.gap
#print axioms Model.decay

end YMCS.Marked.InfiniteBox.Selected
