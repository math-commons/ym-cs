import ChoiceGrid
import InertiaRational

/-!
# One rational family tests all bases and all time schedules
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

theorem rational (p : Scalar l r) (g : InfiniteBox.Theory l F ψ) :
    ∃ (Q : Fin (Module.finrank ℂ (fixedSpace F)) → Mass.Trial)
      (i : Fin (Module.finrank ℂ (fixedSpace F))),
      Choice.Tests F ψ (Mass.word ∘ Q) i := by
  obtain ⟨d,_,_⟩ := FourStrip.dimension p g
  haveI := d
  let m := Module.finrank ℂ (fixedSpace F)
  obtain ⟨_,μ,v,q⟩ := scalar_gap p
  obtain ⟨Q,h⟩ := Inertia.lower p g v (show m ≤ Module.finrank ℂ (fixedSpace F) from le_rfl)
  let W := Mass.word ∘ Q
  have w := h.independent g (q g)
  have y : Complete F ψ W := by
    let V (i) := vacuumPart F (ψ (W i))
    have s : Submodule.span ℂ (Set.range V) ≤ fixedSpace F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (fixed_iff _).mpr (Space.vac_fixed _ _)
    have j := Submodule.eq_of_le_of_finrank_eq s ((finrank_span_eq_card w).trans (Fintype.card_fin m))
    refine ⟨w,fun x h => ?_⟩
    have a : x ∈ Submodule.span ℂ (Set.range V) := j.symm ▸ (fixed_iff _).mpr h
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp a
  obtain ⟨u,b,i,e⟩ := y.vacuum g
  exact ⟨Q,i,y,u,b,e⟩

theorem Tests.grid {i : Fin m} (b : Choice.Tests F ψ R i)
    (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) (g : Grows J B₀ N₀) :
    ∃ A : ι → Finset ℝ, FewTimes J N₀ r A ∧
      (Agree l J B₀ N₀ ↔ ∀ j, j ≠ i → ExtraReadings J B₀ N₀ A l (R j).data) := by
  obtain ⟨A,c,k⟩ := g.finite_test s
  refine ⟨A,c,?_,?_⟩
  · intro a j _
    rw [k _ (R j).upper.1,all_periods]
    intro T u
    exact a (fun i => some (T i)) ⟨g,u⟩ (R j).data (R j).upper.1
  intro a τ h
  exact (b.equivalent s t h).mpr fun j y =>
    h.of_all (R j).upper.1 ((k _ (R j).upper.1).mp (a j y))

#print axioms rational
#print axioms Tests.grid

end YMCS.Marked.InfiniteBox.Choice
