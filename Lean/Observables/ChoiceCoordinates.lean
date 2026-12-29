import ChoiceFunctional

/-!
# Evaluating a linear functional in stationary sector coordinates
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

def valueIn (S : Sectors F ψ R₀ n) (j : Fin n) (x : E) := ⟪S.vec j,x⟫_ℂ / (S.weight j:ℂ)

def character (S : Sectors F ψ R₀ n) (j : Fin n) (x : StateWord) :=
  valueIn S j (vacuumPart F (ψ x))

lemma weight_ne (S : Sectors F ψ R₀ n) (i : Fin n) : (S.weight i:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (S.weight_pos i).ne'

lemma coord_proj (p : Scalar l r) (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) (i : Fin n) {x : E} (a : invariant F x) :
    S.proj i x = valueIn S i x • S.vec i := by
  obtain ⟨c,w⟩ := S.single p t e i a
  have b : ⟪S.vec i,x⟫_ℂ = c*(S.weight i:ℂ) := by
    calc
      _ = ⟪S.proj i (S.vec i),x⟫_ℂ := by rw [S.own p t e]
      _ = _ := by
        rw [S.symmetric p t e,w,inner_smul_right,inner_self_eq_norm_sq_to_K]
        simp [Sectors.weight]
  rw [w,valueIn,b,mul_div_cancel_right₀ _ (weight_ne S i)]

lemma evaluate (p : Scalar l r) (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) (D : E →ₗ[ℂ] ℂ) {x : E} (a : invariant F x) :
    D x = ∑ i, D (S.vec i) * valueIn S i x := by
  calc
    D x = D (∑ i, S.proj i x) := by rw [S.resolve e t]
    _ = _ := by
      rw [map_sum]
      exact sum_congr rfl fun i _ => by rw [coord_proj p t e S i a,map_smul,smul_eq_mul,mul_comm]

lemma RepresentsLaw.expand (p : Scalar l r) (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) (h : RepresentsLaw F ψ D₀ χ) (x : StateWord) :
    χ x = ∑ i, D₀ (S.vec i) * character S i x :=
  (h x).symm.trans (evaluate p t e S D₀ (Space.vac_fixed F (ψ x)))

lemma reflected (p : Scalar l r) (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) (i : Fin n) (x y : StateWord) :
    ⟪S.vec i,profile F ψ x y⟫_ℂ = ⟪ψ y,S.proj i (ψ x)⟫_ℂ :=
  by rw [← Multiples.atom];exact (S.coordinate p t e i (.atom x) (.atom y)).trans (S.compress p t e i _ _)

#print axioms weight_ne
#print axioms coord_proj
#print axioms evaluate
#print axioms RepresentsLaw.expand
#print axioms reflected

end YMCS.Marked.InfiniteBox.Choice
