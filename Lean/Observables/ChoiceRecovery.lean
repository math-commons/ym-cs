import ChoiceUnique

/-!
# Recover the whole hierarchy or track it even when the weights drift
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

theorem Tests.unique [J.NeBot] {i : Fin m} (b : Choice.Tests F ψ R i)
    (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) (h : Schedule J B₀ N₀ τ)
    (e : Represents F ψ R₀) (S : Sectors F ψ R₀ n) :
    (∃! q, Probability q ∧ Converges J (observations l B₀ τ) (mixture S q)) ↔
      ∀ j, j ≠ i → ∃ z, Tendsto (fun k => observations l B₀ τ k (R j)) J (𝓝 z) := by
  rw [← b.convergence s t h e S]
  refine ⟨fun x => x.exists,?_⟩
  rintro ⟨q,a,g⟩
  exact ⟨q,⟨a,g⟩,fun y u => mixture_injective s t e S (funext fun x =>
    tendsto_nhds_unique (u.2 x) (g x))⟩

def forecast (S : Sectors F ψ R₀ n) (R : Fin m → StateWord)
    (U : Fin n → Fin m → ℂ) (χ : StateWord → ℂ) (x : StateWord) :=
  ∑ i, sumAt (U i) R χ * character S i x

theorem Complete.predict (b : Complete F ψ R) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀) (S : Sectors F ψ R₀ n) :
    ∃ U : Fin n → Fin m → ℂ, (∀ q : Fin n → ℝ, ∀ i, sumAt (U i) R (mixture S q) = (q i:ℂ)) ∧
      ∀ (B : ι → Cylinder.Base) (N : ι → ℕ) (τ : ι → Option ℝ), Schedule J B N τ →
      ∀ x, Tendsto (fun i => observations l B τ i x - forecast S R U (observations l B τ i) x)
        J (𝓝 0) := by
  obtain ⟨U,y⟩ := recover s t e S b
  refine ⟨U,y,fun B N τ h x => ?_⟩
  rw [tendsto_iff_ultrafilter]
  intro u a
  obtain ⟨q,_,k⟩ := h.cluster s t e S u a
  have j (z : Fin n) : Tendsto (fun i => sumAt (U z) R (observations l B τ i)) (↑u)
      (𝓝 (sumAt (U z) R (mixture S q))) := sum_limit _ fun i => k (R i)
  have c := (k x).sub (tendsto_finsetSum univ fun z _ => (j z).mul_const (character S z x))
  simp_rw [y] at c
  simpa only [forecast,mixture,sub_self] using c

#print axioms Tests.unique
#print axioms Complete.predict

end YMCS.Marked.InfiniteBox.Choice
