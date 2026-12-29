import SelectedRates

/-!
# The mass threshold and its positive multiples remain essential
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

lemma Model.step (i : 0 < t₀) (v : 0 < μ)
    (b : ∀ x, CommonTime.excited (h.flow q) x →
      ‖(h.flow q).T t₀ x‖ ≤ exp (-(t₀:ℝ)*μ)*‖x‖) :
    Gap (h.flow q) μ := by
  intro x d
  apply (CommonTime.sharpen _).mp
  refine ⟨exp (t₀*μ)*‖x‖,fun s => ?_⟩
  rw [CommonTime.weight,← le_inv_mul_iff₀ (exp_pos _),← exp_neg,← neg_mul]
  exact Space.between_times t₀ i v b x d s

theorem Model.edge (u : Active (h.flow q)) (i : 0 < t₀) :
    SpectralPair.Approx (h.flow q) t₀ (SpectralPair.value t₀ (h.mass q)) := by
  by_contra w
  obtain ⟨δ,b,_,e⟩ := SpectralPair.no_approx w
  obtain ⟨v,z,y⟩ := h.best u
  obtain ⟨ν,o,m⟩ := SpectralPair.room_above t₀ (h.mass q) b
  refine o.not_ge (y ν (h.step i (v.trans o) ?_))
  intro x d
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (SpectralPair.excluded_edge d z e).trans (mul_le_mul_of_nonneg_right m.le (sq_nonneg _))

lemma Model.powers (b : SpectralPair.Approx (h.flow q) t₀ α) (p : 0 < m) :
    SpectralPair.Approx (h.flow q) t₀ (α^m) := by
  obtain ⟨i,k,g⟩ := h.spectrum.mp b
  refine h.spectrum.mpr ⟨i,k,?_⟩
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases a : m = 0
    · simpa [a] using g
    rw [pow_succ]
    exact h.S.multiply h.scalar h.theory h.rep (ih (by omega)) g

theorem Model.multiples (u : Active (h.flow q)) (i : 0 < t₀) (p : 0 < m) :
    Essential (h.flow q) t₀ (SpectralPair.value t₀ (m*h.mass q)) := by
  obtain ⟨a,b⟩ := SpectralPair.range i (h.best u).1
  rw [Multiples.multiple]
  exact (h.essential (pow_nonneg a.le _) (pow_lt_one₀ a.le b p.ne')).mpr
    (h.spectrum.mp (h.powers (h.edge u i) p))

#print axioms Model.step
#print axioms Model.edge
#print axioms Model.powers
#print axioms Model.multiples

end YMCS.Marked.InfiniteBox.Selected
