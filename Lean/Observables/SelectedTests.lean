import SelectedVariance

/-!
# A finite cluster test for uniqueness using the stationary word basis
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

lemma Model.constant (a : Probability q) (x : StateWord) (v : h.plateau q x = 0)
    (i : Fin n) (b : q i ≠ 0) : character h.S i x = Choice.mixture h.S q x := by
  rw [h.variance a] at v
  have k := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (a.1 i) (sq_nonneg _))).mp v i (mem_univ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp k).resolve_left b)))

lemma atomic (a : Probability q) : Fintype.card (Visible q) = 1 ↔ ∃ i, q = point i := by
  constructor
  · intro v
    obtain ⟨i,h⟩ := Fintype.card_eq_one_iff.mp v
    have z (k : Fin n) (w : k ≠ i.val) : q k = 0 := by
      by_contra j
      exact w (congrArg Subtype.val (h ⟨k,j⟩))
    have u := a.2
    rw [sum_eq_single i.val (fun k _ j => z k j) (fun b => (b (mem_univ _)).elim)] at u
    refine ⟨i,funext fun k => ?_⟩
    by_cases c : k = i.val
    · rw [c,point,if_pos rfl,u]
    rw [point,if_neg c,z k c]
  rintro ⟨i,rfl⟩
  exact point_card i

lemma Model.atomic_limit (i : Fin n) (x y : StateWord) :
    h.limit (point i) x y = conj (character h.S i y) * character h.S i x := by
  simp [Model.limit,point,apply_ite,ite_mul]

lemma Model.point_plateau (i : Fin n) (x : StateWord) : h.plateau (point i) x = 0 := by
  rw [Model.plateau,h.atomic_limit,h.point_law]
  simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]

theorem Model.finite_criterion (a : Probability q) {i : Fin m} (b : Choice.Tests F ψ R i) :
    UniqueVacuum (h.flow q) (h.words q) ↔ ∀ j, j ≠ i → h.plateau q (R j) = 0 := by
  rw [h.unique a,atomic a]
  constructor
  · rintro ⟨k,rfl⟩ j _
    exact h.point_plateau k _
  intro v
  obtain ⟨k,w⟩ : ∃ k, q k ≠ 0 := by
    by_contra! z
    simpa [z] using a.2
  refine ⟨k,Choice.mixture_injective h.scalar h.theory h.rep h.S ?_⟩
  refine b.detect h.theory (Choice.law_of_integral h.S q) (Choice.law_of_integral h.S (point k))
    ((h.normalized a).trans (h.normalized (point_prob k)).symm) ?_
  intro j u
  rw [h.point_law,h.constant a _ (v j u) k w]

#print axioms Model.constant
#print axioms atomic
#print axioms Model.atomic_limit
#print axioms Model.point_plateau
#print axioms Model.finite_criterion

end YMCS.Marked.InfiniteBox.Selected
