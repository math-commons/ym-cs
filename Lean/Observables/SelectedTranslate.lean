import SelectedUniform

/-!
# The mixture assigns the same value at all positive-time placements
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

lemma common_lift (P : Plan m) (u v : Period) (a : Upper (InfiniteBox.shift P u)) (b : Upper (InfiniteBox.shift P v)) :
    ∃ s t : ℝ≥0,
      advance (travel ⟨m,InfiniteBox.shift P u,a⟩ v) s = advance (travel ⟨m,InfiniteBox.shift P v,b⟩ u) t := by
  refine ⟨⟨max (v 2 - u 2) 0,le_max_right _ _⟩,⟨max (u 2 - v 2) 0,le_max_right _ _⟩,?_⟩
  simp only [advance,Space.travel,move,shift,StateWord.mk.injEq,heq_eq_eq,true_and]
  congr 1
  funext j k
  by_cases z : k = 2
  · simp [Space.flat,clock,z]
    change P.pos j 2 + u 2 + max (v 2 - u 2) 0 = P.pos j 2 + v 2 + max (u 2-v 2) 0
    cases le_total (u 2) (v 2) with
    | inl g => rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
    | inr g => rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
  simp [Space.flat,clock,z]
  ring

include h in
lemma Model.transport (x : StateWord) (u : Period) (t : ℝ≥0) :
    vacuumPart F (ψ (advance (travel x u) t)) = vacuumPart F (ψ x) := by
  obtain ⟨U,a⟩ := Space.action h.theory.products
  rw [Multiples.raise h.theory,← a.2,h.shift_proj a]

lemma Model.translate (q : Fin n → ℝ) (P : Plan m) (u v : Period)
    (a : Upper (InfiniteBox.shift P u)) (b : Upper (InfiniteBox.shift P v)) :
    Choice.mixture h.S q ⟨m,InfiniteBox.shift P u,a⟩ = Choice.mixture h.S q ⟨m,InfiniteBox.shift P v,b⟩ := by
  obtain ⟨s,t,k⟩ := common_lift P u v a b
  rw [← Choice.law_of_integral h.S q _,← Choice.law_of_integral h.S q _,
    ← h.transport _ v s,k,h.transport]

#print axioms common_lift
#print axioms Model.transport
#print axioms Model.translate

end YMCS.Marked.InfiniteBox.Selected
