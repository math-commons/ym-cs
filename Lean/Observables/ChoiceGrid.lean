import ChoiceFinite
import ReadTimeRank

/-!
# At most m minus one words and r minus one extra times test full agreement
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

lemma Schedule.of_all (h : Schedule J B₀ N₀ τ) (w : Function.Injective P.pos)
    (a : AtAll J B₀ N₀ l P) :
    Tendsto (fun j => atTime l (B₀ j) P (τ j)) J (𝓝 (plane l P)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [a _ (half_pos e),h.1.clear w,h.2] with i y b z
  apply lt_of_le_of_lt _ (half_lt_self e)
  cases k : τ i with
  | none => exact (y.cylinder b).2
  | some T => rw [k] at z;exact y T z

def Agree (l : ℕ) (J : Filter ι) (B : ι → Cylinder.Base) (N : ι → ℕ) :=
  ∀ τ : ι → Option ℝ, Schedule J B N τ → AllWords l J B τ

theorem grid (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) (g : Grows J B₀ N₀) :
    ∃ (R : Fin (Module.finrank ℂ (fixedSpace F)) → StateWord)
      (i : Fin (Module.finrank ℂ (fixedSpace F))) (A : ι → Finset ℝ),
      Choice.Tests F ψ R i ∧ FewTimes J N₀ r A ∧
      (Agree l J B₀ N₀ ↔ ∀ j, j ≠ i → ExtraReadings J B₀ N₀ A l (R j).data) := by
  obtain ⟨R,i,b⟩ := omit_one s t
  obtain ⟨A,c,k⟩ := g.finite_test s
  refine ⟨R,i,A,b,c,?_,?_⟩
  · intro a j _
    rw [k _ (R j).upper.1,all_periods]
    intro T u
    exact a (fun i => some (T i)) ⟨g,u⟩ (R j).data (R j).upper.1
  intro a τ h
  exact (b.equivalent s t h).mpr fun j y =>
    h.of_all (R j).upper.1 ((k _ (R j).upper.1).mp (a j y))

theorem one_extra (s : Scalar l 2) (t : InfiniteBox.Theory l F ψ)
    (g : Grows J B₀ N₀) (a : 2 ≤ Module.finrank ℂ (fixedSpace F)) :
    ∃ (x : StateWord) (A : ι → Finset ℝ), FewTimes J N₀ 2 A ∧
      (Agree l J B₀ N₀ ↔ ExtraReadings J B₀ N₀ A l x.data) := by
  obtain ⟨R,i,A,_,h,k⟩ := grid s t g
  have b := (FourStrip.dimension s t).2.2
  have c := le_antisymm b a
  let j : Fin (Module.finrank ℂ (fixedSpace F)) := ⟨1-i.val,by omega⟩
  have d : j ≠ i := by
    intro e
    have w := congrArg Fin.val e
    simp only [j] at w
    omega
  refine ⟨R j,A,h,k.trans ⟨fun a => a _ d,fun w p v => ?_⟩⟩
  have y : p = j := Fin.ext (by unfold j;simp only;omega)
  rwa [y]

#print axioms Schedule.of_all
#print axioms grid
#print axioms one_extra

end YMCS.Marked.InfiniteBox.Choice
