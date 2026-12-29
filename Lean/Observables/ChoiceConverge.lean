import ChoiceRational

/-!
# Limit existence and identification from a single finite family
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

theorem Tests.convergence [J.NeBot] {i : Fin m} (b : Choice.Tests F ψ R i)
    (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) (h : Schedule J B₀ N₀ τ)
    (e : Represents F ψ R₀) (S : Sectors F ψ R₀ n) :
    (∃ q, Probability q ∧ Converges J (observations l B₀ τ) (mixture S q)) ↔
      ∀ j, j ≠ i → ∃ z, Tendsto (fun k => observations l B₀ τ k (R j)) J (𝓝 z) := by
  constructor
  · rintro ⟨_,_,u⟩ j _
    exact ⟨_,u _⟩
  intro y
  obtain ⟨U,a⟩ := Ultrafilter.exists_le J
  obtain ⟨q,c,u⟩ := h.cluster s t e S U a
  obtain ⟨D,w,_⟩ := u.functional (h.refine a) s t
  refine ⟨q,c,fun x => ?_⟩
  rw [tendsto_iff_ultrafilter]
  intro V k
  obtain ⟨q',_,v⟩ := h.cluster s t e S V k
  obtain ⟨D',w',_⟩ := v.functional (h.refine k) s t
  have z := b.detect t w' w ((v.unit (h.refine k)).trans (u.unit (h.refine a)).symm)
  have l : mixture S q' = mixture S q := by
    apply z
    intro j p
    obtain ⟨_,d⟩ := y j p
    exact (tendsto_nhds_unique (v _) (d.mono_left k)).trans
      (tendsto_nhds_unique (d.mono_left a) (u _))
  rw [← l]
  exact v x

lemma Schedule.all_positions (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (w : Function.Injective P.pos)
    {u : Period} (p : Upper (shift P u)) :
    Tendsto (fun j => atTime l (B₀ j) P (τ j)) J (𝓝 (χ ⟨_,_,p⟩)) :=
  (g ⟨_,_,p⟩).congr' ((h.translate l w u).mono fun _ z => z.symm)

#print axioms Tests.convergence
#print axioms Schedule.all_positions

end YMCS.Marked.InfiniteBox.Choice
