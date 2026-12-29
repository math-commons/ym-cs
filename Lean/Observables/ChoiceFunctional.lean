import ChoiceBasis

/-!
# The limiting functional on the stationary space
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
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
open FourStrip (centered_front centered projected inner_linear)
open Quantized (rows)

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

def RepresentsLaw (F : CommonTime.Flow E) (ψ : StateWord → E) (D : E →ₗ[ℂ] ℂ)
    (χ : StateWord → ℂ) := ∀ x, D (vacuumPart F (ψ x)) = χ x

lemma RepresentsLaw.eval (h : RepresentsLaw F ψ D₀ χ) (c : Fin m → ℂ) (R : Fin m → StateWord) :
    D₀ (FourStrip.linear c (rows F ψ R)) = sumAt c R χ := by
  simp only [FourStrip.linear,sumAt,map_sum,map_smul,smul_eq_mul,Quantized.rows,h _]

lemma RepresentsLaw.pair (h : RepresentsLaw F ψ D₀ χ) (x y : StateWord) :
    D₀ (profile F ψ x y) = reflection χ x y := by
  rw [profile,map_smul,h,smul_eq_mul,reflection]

theorem Converges.functional [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) :
    ∃ D : E →ₗ[ℂ] ℂ, RepresentsLaw F ψ D χ ∧ D (ψ empty) = 1 := by
  obtain ⟨R,b⟩ := tests s t
  obtain ⟨D,u⟩ := b.extend χ
  have z : RepresentsLaw F ψ D χ := by
    intro x
    obtain ⟨v,w⟩ := b.2 _ (Space.vac_fixed F (ψ x))
    rw [← w,← g.linear h s t w]
    simp only [FourStrip.linear,sumAt,map_sum,map_smul,smul_eq_mul,Quantized.rows,u]
  refine ⟨D,z,?_⟩
  have w := z empty
  rw [(Space.vac_proj _ _).mpr t.vacuum.2,g.unit h] at w
  exact w

theorem Complete.determines (b : Complete F ψ R)
    {D₁ : E →ₗ[ℂ] ℂ} {χ₁ : StateWord → ℂ}
    (h : RepresentsLaw F ψ D₀ χ) (w : RepresentsLaw F ψ D₁ χ₁)
    (a : ∀ i, χ (R i) = χ₁ (R i)) : χ = χ₁ := by
  funext x
  obtain ⟨v,u⟩ := b.2 _ (Space.vac_fixed F (ψ x))
  rw [← h,← w,← u,h.eval,w.eval]
  simp only [sumAt,a]

#print axioms RepresentsLaw.eval
#print axioms RepresentsLaw.pair
#print axioms Converges.functional
#print axioms Complete.determines

end YMCS.Marked.InfiniteBox.Choice
