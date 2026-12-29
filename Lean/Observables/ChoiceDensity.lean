import ChoiceCoordinates

/-!
# The density of a cluster functional with respect to the unselected state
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

def density (S : Sectors F ψ R₀ n) (D : E →ₗ[ℂ] ℂ) :=
  ∑ i, (D (S.vec i) / (S.weight i:ℂ)) • S.proj i

lemma density_inner (S : Sectors F ψ R₀ n) (D : E →ₗ[ℂ] ℂ) (x y : E) :
    ⟪x,density S D y⟫_ℂ = ∑ i, D (S.vec i) * (⟪x,S.proj i y⟫_ℂ / (S.weight i:ℂ)) := by
  simp only [density,_root_.sum_apply,_root_.smul_apply,inner_sum,inner_smul_right]
  exact sum_congr rfl fun _ _ => by ring

lemma density_own (p : Scalar l r) (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) (D : E →ₗ[ℂ] ℂ) (i : Fin n) :
    ⟪S.vec i,density S D (S.vec i)⟫_ℂ = D (S.vec i) := by
  rw [density_inner,sum_eq_single i]
  · rw [S.own p t e,show ⟪S.vec i,S.vec i⟫_ℂ = (S.weight i:ℂ) by
      rw [inner_self_eq_norm_sq_to_K];simp [Sectors.weight]]
    rw [div_self (weight_ne S i),mul_one]
  · intro j _ h
    rw [show S.proj j (S.vec i) = 0 from S.cross p t e h,inner_zero_right,zero_div,mul_zero]
  exact fun h => (h (mem_univ _)).elim

lemma RepresentsLaw.density (p : Scalar l r) (t : InfiniteBox.Theory l F ψ)
    (e : Represents F ψ R₀) (S : Sectors F ψ R₀ n) (h : RepresentsLaw F ψ D₀ χ)
    (x y : StateWord) :
    reflection χ x y = ⟪ψ y,Choice.density S D₀ (ψ x)⟫_ℂ := by
  rw [← h.pair,evaluate p t e S D₀ ((fixed_iff _).mp (Multiples.profile_fixed _ _ _ _)),density_inner]
  simp only [valueIn,reflected p t e]

#print axioms density_inner
#print axioms density_own
#print axioms RepresentsLaw.density

end YMCS.Marked.InfiniteBox.Choice
