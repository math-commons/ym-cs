import TwoReadLine

/-!
# Detect any split using the effective count at a late period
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

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}

/-- One time selected by the scalar data. If the count never falls to 3/2,
any period at least as long as the starting one is admissible. -/
def Probe (f : ℝ → ℝ) (U V : ℝ) :=
  U ≤ V ∧ ((∃ t, U ≤ t ∧ Stress.effective f t ≤ 3/2) → Stress.effective f V ≤ 3/2)

lemma exists_probe (f : ℝ → ℝ) (U : ℝ) : ∃ V, Probe f U V := by
  by_cases a : ∃ t, U ≤ t ∧ Stress.effective f t ≤ 3/2
  · obtain ⟨t,e,q⟩ := a
    exact ⟨t,e,fun _ => q⟩
  exact ⟨U,le_rfl,fun h => (a h).elim⟩

lemma low_count (h : HeatList f W) (e : unitWeight W 1 ≠ 1) :
    ∀ᶠ t in atTop, Stress.effective f t ≤ 3/2 := by
  have a := lt_of_le_of_ne (unit_bounds h 1).2 e
  have b : Stress.Edge W 1 :=
    ⟨one_pos,(div_lt_one h.top).mp a,fun i p => by rw [show i=0 by omega]⟩
  exact ((b.effective_limit h).eventually (gt_mem_nhds (by norm_num :
    ((1:ℕ):ℝ) < 3/2))).mono fun _ y => y.le

lemma Probe.small (a : Probe f U V) (h : HeatList f W) (p : 0 < U)
    (e : unitWeight W 1 ≠ 1) : unitWeight W 1 ^ V ≤ 1/2 := by
  have q := p.trans_le a.1
  have j := (Stress.effective_ge h q).trans (a.2
    ((eventually_ge_atTop U).and (low_count h e)).exists)
  have t := (Stress.relative_list h).sides 2 q
  rw [Stress.mass_log h,← t] at j
  rw [sum_range_succ,sum_range_succ,sum_range_zero,Stress.unit_top h,one_rpow] at j
  linarith only [j,rest_nn (Stress.relative_list h) 2 V]

#print axioms exists_probe
#print axioms low_count
#print axioms Probe.small

end YMCS.Marked.InfiniteBox.Cylinder
