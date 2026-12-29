import SelectedBasis

/-!
# Pure sector laws and uniqueness of the vacuum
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

def point (j i : Fin n) : ℝ := if i = j then 1 else 0

lemma point_prob (j : Fin n) : Probability (point j) := by
  constructor
  · intro i
    unfold point
    split <;> norm_num
  simp [point]

lemma point_card (j : Fin n) : Fintype.card (Visible (point j)) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨j,by simp [point]⟩,fun i => Subtype.ext ?_⟩
  by_contra b
  exact i.property (if_neg b)

lemma Model.point_law (i : Fin n) : Choice.mixture h.S (point i) = character h.S i := by
  funext x
  simp [Choice.mixture,point,apply_ite,ite_mul]

theorem Model.unique (a : Probability q) :
    UniqueVacuum (h.flow q) (h.words q) ↔ Fintype.card (Visible q) = 1 := by
  let w : fixedSpace (h.flow q) := ⟨_,(fixed_iff _).mpr (h.vacuum a).2⟩
  have y : w ≠ 0 := by
    intro e
    have k : h.words q empty = 0 := congrArg Subtype.val e
    simpa [k] using (h.vacuum a).1
  rw [← h.count,finrank_eq_one_iff_of_nonzero w y]
  constructor
  · intro g
    apply top_unique
    intro x _
    obtain ⟨c,b⟩ := g x ((fixed_iff _).mp x.property)
    exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext b⟩
  intro g x u
  let v : fixedSpace (h.flow q) := ⟨x,(fixed_iff _).mpr u⟩
  obtain ⟨c,k⟩ := Submodule.mem_span_singleton.mp
    (show v ∈ Submodule.span ℂ {w} by rw [g];trivial)
  exact ⟨c,congrArg Subtype.val k⟩

theorem Model.pure (i : Fin n) : UniqueVacuum (h.flow (point i)) (h.words (point i)) :=
  (h.unique (point_prob i)).mpr (point_card i)

#print axioms point_prob
#print axioms point_card
#print axioms Model.point_law
#print axioms Model.unique
#print axioms Model.pure

end YMCS.Marked.InfiniteBox.Selected
