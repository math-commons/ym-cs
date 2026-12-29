import ChoiceTime

/-!
# Boundedness and joint comparisons for schedules including time-first limits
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

def observations (l : ℕ) (B : ι → Cylinder.Base) (τ : ι → Option ℝ) (i : ι) :=
  law l (B i) (τ i)

lemma Schedule.bounded (h : Schedule J B₀ N₀ τ) (s : Scalar l r) (x : StateWord) :
    ∃ K : ℝ, ∀ᶠ i in J, observations l B₀ τ i x ∈ Metric.closedBall (plane l x.data) K := by
  obtain ⟨ε,e⟩ := exists_gt (Real.sqrt (|fluctuation l x.data| *((r:ℝ)-1)))
  refine ⟨ε,?_⟩
  filter_upwards [h.1.displacement s x.upper e,h.1.clear x.upper.1,h.2] with i a b t
  rw [Metric.mem_closedBall]
  unfold observations law
  cases k : τ i with
  | none => exact (a.cylinder b).2
  | some T => rw [k] at t;exact a T t

lemma Schedule.compare (h : Schedule J B₀ N₀ τ)
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d (pref d) μ)
    (p : 0 < d) (v : 0 < μ) (R : Fin m → StateWord) (c : Fin m → ℂ) :
    ∀ᶠ i in J, ‖sumAt c R (observations l B₀ τ i) - sumAt c R (sample l (B₀ i) (anchorTime N₀ i))‖^2 ≤
      |testAt c R (readPair l ((B₀ i).period (N₀ i)))| * allowance d μ (N₀ i) := by
  filter_upwards [Choice.compare f a p v h.1 R c,h.2,
    eventually_all.mpr fun j => late_separated h.1 (R j).upper.1] with i e t b
  unfold observations
  cases k : τ i with
  | none =>
    have u : Tendsto (fun T => sumAt c R (sample l (B₀ i) T)) atTop
        (𝓝 (sumAt c R (law l (B₀ i) none))) := sum_limit c fun j =>
      tends l (B₀ i).px (B₀ i).py (b j)
    exact le_of_tendsto ((u.sub_const _).norm.pow 2) ((eventually_ge_atTop _).mono e)
  | some T => rw [k] at t;exact e T t

lemma Schedule.extract (h : Schedule J B₀ N₀ τ) (s : Scalar l r)
    (U : Ultrafilter ι) (a : ↑U ≤ J) :
    ∃ χ : StateWord → ℂ, ∀ x, Tendsto (fun i => observations l B₀ τ i x) (↑U) (𝓝 (χ x)) := by
  have w (x) : ∃ z, Tendsto (fun i => observations l B₀ τ i x) (↑U) (𝓝 z) := by
    obtain ⟨b,k⟩ := h.bounded s x
    let g := fun i => observations l B₀ τ i x
    obtain ⟨u,_,t⟩ := (isCompact_closedBall (plane l x.data) b).ultrafilter_le_nhds (U.map g)
      (le_principal_iff.mpr (k.filter_mono a))
    exact ⟨u,t⟩
  choose χ u using w
  exact ⟨χ,u⟩

#print axioms Schedule.bounded
#print axioms Schedule.compare
#print axioms Schedule.extract

end YMCS.Marked.InfiniteBox.Choice
