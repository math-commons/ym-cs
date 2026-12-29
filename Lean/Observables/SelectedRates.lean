import SelectedEssential

/-!
# The sharp mass exists in every active selected theory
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

def Model.rates (q : Fin n → ℝ) := {μ : ℝ | Gap (h.flow q) μ}
def Model.mass (q : Fin n → ℝ) := sSup (h.rates q)

lemma Model.faithful (q : Fin n → ℝ) (t : ℝ≥0) : Function.Injective ((h.flow q).T t) :=
  fun _ _ b => Subtype.ext (Elementary.flow_faithful h.theory t (congrArg Subtype.val b))

lemma Model.bdd (u : Active (h.flow q)) : BddAbove (h.rates q) := by
  obtain ⟨x,d,b⟩ := u
  have p : 0 < ‖x‖ := norm_pos_iff.mpr b
  have g : 0 < ‖(h.flow q).T 1 x‖ := norm_pos_iff.mpr
    (fun a => b (h.faithful q 1 (a.trans (map_zero _).symm)))
  refine ⟨-log (‖(h.flow q).T 1 x‖ / ‖x‖),fun μ k => ?_⟩
  have f := k x d 1
  rw [NNReal.coe_one,neg_one_mul] at f
  rw [le_neg,Real.log_le_iff_le_exp (div_pos g p)]
  exact (div_le_iff₀ p).mpr f

lemma Model.closed_rates (q : Fin n → ℝ) : IsClosed (h.rates q) := by
  simp only [Model.rates,CommonTime.Gap,CommonTime.sharp,Set.setOf_forall]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const ?_
  fun_prop

theorem Model.best (u : Active (h.flow q)) :
    0 < h.mass q ∧ Gap (h.flow q) (h.mass q) ∧ ∀ μ, Gap (h.flow q) μ → μ ≤ h.mass q := by
  obtain ⟨_,μ,p,g⟩ := scalar_gap h.scalar
  have k : μ ∈ h.rates q := h.gap q (g h.theory)
  have b := h.bdd u
  exact ⟨p.trans_le (le_csSup b k),(h.closed_rates q).csSup_mem ⟨μ,k⟩ b,
    fun _ v => le_csSup b v⟩

theorem Model.lower (u : Active (h.flow q)) (v : Survives l) : Mass.gap l ≤ h.mass q :=
  (h.best u).2.2 _ (h.gap q (Mass.exact_gap h.scalar v h.theory).2.1)

#print axioms Model.faithful
#print axioms Model.bdd
#print axioms Model.closed_rates
#print axioms Model.best
#print axioms Model.lower

end YMCS.Marked.InfiniteBox.Selected
