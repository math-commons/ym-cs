import SelectedTranslate

/-!
# A translated pair is the squared norm of the single field also after sector selection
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

def Model.single (q : Fin n → ℝ) (p : Label) (a : 0 < τ₀) :=
  h.prepare q (FiniteRead.Fusion.state ψ p a)

lemma Model.pair_norm (a : Probability q) (t : 0 < τ₀) (p : Label) (b : Period)
    (c : Upper (normalPair p τ₀ b)) :
    ‖Choice.mixture h.S q (word (normalPair p τ₀ b))‖ = ‖h.single q p t‖^2 := by
  let x := Elementary.point p (clock τ₀) (by rwa [clock_two])
  let u := clock (((Multiples.room x).choose:ℝ)/3)
  have e : (cardPair x x).data = InfiniteBox.shift (upright p τ₀) u := by
    unfold cardPair FourStrip.panel
    simp only [NNReal.coe_zero,move_zero]
    rfl
  have y : Upper (InfiniteBox.shift (upright p τ₀) u) := e ▸ (cardPair x x).upper
  have w : (⟨2,InfiniteBox.shift (upright p τ₀) u,y⟩ : StateWord) = cardPair x x := by
    simp only [cardPair,FourStrip.panel,NNReal.coe_zero,move_zero,StateWord.mk.injEq]
    exact ⟨rfl,HEq.rfl⟩
  have r := h.translate q (upright p τ₀) b u c y
  rw [w] at r
  rw [FiniteRead.Fusion.Strong.word,dif_pos c]
  refine (congrArg norm r).trans ?_
  have k := congrArg norm (h.inner a x x)
  have d : ‖InfiniteBox.sign x.data‖ = 1 := by
    change ‖InfiniteBox.sign (Elementary.atom p (clock τ₀))‖ = 1
    simp [InfiniteBox.sign,Elementary.atom,parity]
    split <;> simp
  rw [inner_self_eq_norm_sq_to_K,Choice.reflection,norm_mul,d,one_mul,norm_pow] at k
  simpa [Model.single,Model.words,FiniteRead.Fusion.state,x] using k.symm

#print axioms Model.pair_norm

end YMCS.Marked.InfiniteBox.Selected
