import ReadFinite

/-!
# Control of exponential sums by a finite set of unmarked thermal times
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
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

variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}
variable {S : Base}

def powerAt (W : ℕ → ℝ) (i : ℕ) (T : ℝ) := ((unitWeight W i ^ T : ℝ) : ℂ)

def SampleTimes (W : ℕ → ℝ) (d : ℕ) (U : ℝ) (A : Finset ℝ) :=
  U ∈ A ∧ Controls (range d) (powerAt W) U A

theorem sample_times (h : HeatList f W) (p : 0 < U) (q : 0 < d) :
    ∃ A, SampleTimes W d U A := by
  refine include_start (K:=1) q ?_ ?_
  · intro k _ t e
    have y := unit_bounds h k
    rw [powerAt,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg y.1 _)]
    exact rpow_le_one y.1 y.2 (p.le.trans e)
  intro t _
  rw [powerAt,Stress.unit_top h,one_rpow,Complex.ofReal_one]

lemma SampleTimes.size {A : Finset ℝ} (h : SampleTimes W d U A) :
    U ∈ A ∧ (A.erase U).card ≤ d-1 ∧ ∀ t ∈ A, U ≤ t := by
  refine ⟨h.1,?_,h.2.2.1⟩
  rw [card_erase_of_mem h.1]
  have y := h.2.1
  rw [card_range] at y
  omega

def amplitudes (W : ℕ → ℝ) (y : SeriesSpace) (R : ℝ) (c : ℂ) (i : ℕ) :=
  powerAt W i (-(R/2)) * conj (y i) - c

theorem eval_amplitudes (h : HeatList f W) (p : 0 < R) (q : R < T) (y : SeriesSpace)
    (c : ℂ) (d : ℕ) :
    evalAt (range d) (powerAt W) (amplitudes W y R c) T =
      Partial W y d (T-R/2) - ((∑ i ∈ range d, unitWeight W i ^ T : ℝ):ℂ) * c := by
  rw [evalAt,Partial,Complex.ofReal_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [amplitudes,markedTerm,powerAt,sub_eq_add_neg]
  rw [Real.rpow_add' (unit_bounds h i).1 (by linarith : T+ -(R/2) ≠ 0),Complex.ofReal_mul]
  ring

#print axioms sample_times
#print axioms SampleTimes.size
#print axioms eval_amplitudes

end YMCS.Marked.InfiniteBox.Cylinder
