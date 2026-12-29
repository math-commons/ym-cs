import SelectedFlow

/-!
# Vacuum expectation of an arbitrary retained word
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

lemma Model.mean (a : Probability q) (x : StateWord) :
    ⟪h.words q empty,h.words q x⟫_ℂ = mixture h.S q x := by
  rw [Model.words,Model.words,h.pair a,Choice.density_inner,Choice.mixture]
  apply sum_congr rfl
  intro i _
  rw [Choice.integral_vec h.scalar h.theory h.rep,
    ← Choice.reflected h.scalar h.theory h.rep,Multiples.profile_empty h.theory]
  rfl

lemma Model.unit (i : Fin n) : character h.S i empty = 1 := by
  rw [character,Choice.valueIn,(Space.vac_proj _ _).mpr h.theory.vacuum.2]
  have z := h.S.symmetric h.scalar h.theory h.rep i (h.S.vec i) (ψ empty)
  rw [h.S.own h.scalar h.theory h.rep,h.S.proj_empty h.rep h.theory] at z
  rw [z,show ⟪h.S.vec i,h.S.vec i⟫_ℂ = (h.S.weight i:ℂ) by
    rw [inner_self_eq_norm_sq_to_K];simp [Sectors.weight],div_self (Choice.weight_ne _ _)]

lemma Model.normalized (a : Probability q) : mixture h.S q empty = 1 := by
  simp only [Choice.mixture,h.unit,mul_one,← Complex.ofReal_sum,a.2,Complex.ofReal_one]

lemma Model.vacuum (a : Probability q) :
    ‖h.words q empty‖ = 1 ∧ invariant (h.flow q) (h.words q empty) := by
  constructor
  · have b := h.mean a empty
    rw [inner_self_eq_norm_sq_to_K,h.normalized a] at b
    have c : (‖h.words q empty‖ : ℝ) ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow,Complex.ofReal_one]
      exact b
    nlinarith [norm_nonneg (h.words q empty)]
  · intro t
    rw [Model.words,h.intertwine,h.theory.vacuum.2]

#print axioms Model.mean
#print axioms Model.unit
#print axioms Model.normalized
#print axioms Model.vacuum

end YMCS.Marked.InfiniteBox.Selected
