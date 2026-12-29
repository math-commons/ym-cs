import ChoiceConverge

/-!
# Recovering every mixture weight from a fixed list of words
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

def integrate (S : Sectors F ψ R₀ n) (q : Fin n → ℝ) : E →ₗ[ℂ] ℂ :=
  ∑ i, ((q i:ℂ)/(S.weight i:ℂ)) • (innerSL ℂ (S.vec i)).toLinearMap

lemma integral_value (S : Sectors F ψ R₀ n) (q : Fin n → ℝ) (x : E) :
    integrate S q x = ∑ i, (q i:ℂ) * valueIn S i x := by
  simp only [integrate,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,valueIn]
  refine sum_congr rfl fun i _ => ?_
  change (q i:ℂ) / (S.weight i:ℂ) * ⟪S.vec i,x⟫_ℂ = _
  ring

lemma law_of_integral (S : Sectors F ψ R₀ n) (q : Fin n → ℝ) :
    RepresentsLaw F ψ (integrate S q) (mixture S q) := fun _ => integral_value S q _

lemma integral_vec (s : Scalar l r) (t : InfiniteBox.Theory l F ψ)
    (e : Represents F ψ R₀) (S : Sectors F ψ R₀ n) (q : Fin n → ℝ) (i : Fin n) :
    integrate S q (S.vec i) = (q i:ℂ) := by
  rw [integral_value,sum_eq_single i]
  · rw [valueIn,show ⟪S.vec i,S.vec i⟫_ℂ = (S.weight i:ℂ) by
      rw [inner_self_eq_norm_sq_to_K];simp [Sectors.weight],div_self (weight_ne S i),mul_one]
  · intro j _ h
    have a := coord_proj s t e S j (S.joint i).1
    rw [show S.proj j (S.vec i) = 0 from S.cross s t e h] at a
    exact mul_eq_zero_of_right _ ((smul_eq_zero.mp a.symm).resolve_right (S.live j))
  exact fun h => (h (mem_univ _)).elim

theorem recover (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) (b : Complete F ψ R) :
    ∃ U : Fin n → Fin m → ℂ, ∀ q : Fin n → ℝ, ∀ i, sumAt (U i) R (mixture S q) = (q i:ℂ) := by
  choose U h using fun i => b.2 _ (S.joint i).1
  refine ⟨U,fun q i => ?_⟩
  rw [← (law_of_integral S q).eval,h,integral_vec s t e]

theorem mixture_injective (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) : Function.Injective (mixture S) := by
  obtain ⟨R,b⟩ := tests s t
  obtain ⟨U,u⟩ := recover s t e S b
  intro q p h
  funext i
  apply Complex.ofReal_injective
  rw [← u q,← u p,h]

#print axioms integral_value
#print axioms law_of_integral
#print axioms integral_vec
#print axioms recover
#print axioms mixture_injective

end YMCS.Marked.InfiniteBox.Choice
