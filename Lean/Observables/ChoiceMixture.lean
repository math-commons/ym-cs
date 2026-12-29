import ChoiceProbabilities

/-!
# One probability vector serves all products in a chosen limit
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

def Probability (q : Fin n → ℝ) := (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

def mixture (S : Sectors F ψ R₀ n) (q : Fin n → ℝ) (x : StateWord) :=
  ∑ i, (q i:ℂ) * character S i x

theorem Converges.mixture [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀) (S : Sectors F ψ R₀ n) :
    ∃ q : Fin n → ℝ, Probability q ∧ χ = Choice.mixture S q := by
  obtain ⟨D,w,v⟩ := g.functional h s t
  have k i := Complex.nonneg_iff.mp (g.nonnegative h s t e S w i)
  let q (i) := (D (S.vec i)).re
  have a (i) : (q i:ℂ) = D (S.vec i) := by
    apply Complex.ext
    · rfl
    exact (k i).2
  refine ⟨q,⟨fun i => (k i).1,?_⟩,?_⟩
  · unfold q
    rw [← Complex.re_sum,← map_sum,S.total,v,Complex.one_re]
  funext x
  rw [w.expand s t e S]
  simp only [Choice.mixture,a]

lemma reference (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) : Probability S.weight ∧ mean l = mixture S S.weight := by
  refine ⟨⟨fun i => (S.weight_pos i).le,S.total_weight s t e⟩,?_⟩
  funext x
  rw [mean_inner t,← S.total, sum_inner]
  exact sum_congr rfl fun i _ => (mul_div_cancel₀ _ (weight_ne S i)).symm

theorem Schedule.cluster (h : Schedule J B₀ N₀ τ) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀) (S : Sectors F ψ R₀ n)
    (U : Ultrafilter ι) (a : ↑U ≤ J) :
    ∃ q : Fin n → ℝ, Probability q ∧ Converges (↑U) (observations l B₀ τ) (mixture S q) := by
  obtain ⟨χ,g⟩ := h.extract s U a
  obtain ⟨q,w,y⟩ := Converges.mixture (h.refine a) g s t e S
  exact ⟨q,w,by rw [← y];exact g⟩

#print axioms Converges.mixture
#print axioms reference
#print axioms Schedule.cluster

end YMCS.Marked.InfiniteBox.Choice
