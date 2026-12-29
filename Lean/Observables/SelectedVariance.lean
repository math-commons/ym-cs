import SelectedTime

/-!
# The nondecaying connected term is a variance of sector means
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

def Model.plateau (q : Fin n → ℝ) (x : StateWord) :=
  (h.limit q x x).re - ‖Choice.mixture h.S q x‖^2

lemma Model.variance (a : Probability q) (x : StateWord) :
    h.plateau q x = ∑ i, q i * ‖character h.S i x - Choice.mixture h.S q x‖^2 := by
  let z := Choice.mixture h.S q x
  let f := fun i => character h.S i x
  have b : (h.limit q x x).re = ∑ i, q i * ‖f i‖^2 := by
    simp [Model.limit,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply,f]
  have c : (∑ i, q i * (conj (f i) * z).re) = ‖z‖^2 := by
    have w : (∑ i, (q i:ℂ) * (conj (f i) * z)) = conj z * z := by
      conv => rhs; lhs; rw [show z = ∑ i, (q i:ℂ) * f i from rfl]
      simp only [map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_assoc]
    simpa [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply] using
      congrArg Complex.re w
  rw [Model.plateau,b]
  change _ - ‖z‖^2 = ∑ i, q i * ‖f i - z‖^2
  have d (u : ℂ) : ‖u-z‖^2 = ‖u‖^2 + ‖z‖^2 - 2*(conj u * z).re := by
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
    ring
  simp_rw [d,mul_sub,mul_add,← mul_assoc (q _) 2]
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,a.2,one_mul]
  rw [show (∑ i, q i * 2 * (conj (f i) * z).re) = 2 * ‖z‖^2 by
    rw [← c,mul_sum];exact sum_congr rfl fun _ _ => by ring]
  ring

#print axioms Model.variance

end YMCS.Marked.InfiniteBox.Selected
