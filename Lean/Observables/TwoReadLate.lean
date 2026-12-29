import TwoReadUniform

/-!
# Every sufficiently long period is a probe and the first dyadic crossing works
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

lemma constant_top (h : HeatList f W) (b : unitWeight W 1 = 1) (p : 0 < T) :
    3/2 < Stress.effective f T := by
  apply lt_of_lt_of_le _ (Stress.effective_ge h p)
  have z := leftOver_pos h 2 p
  rw [leftOver_two h,b,one_rpow] at z
  linarith only [z]

theorem eventual_probe (h : HeatList f W) (p : 0 < U) :
    ∀ᶠ t in atTop, Probe f U t := by
  by_cases b : unitWeight W 1 = 1
  · filter_upwards [eventually_ge_atTop U] with t q
    refine ⟨q,?_⟩
    rintro ⟨v,i,j⟩
    exact ((constant_top h b (p.trans_le i)).not_ge j).elim
  filter_upwards [eventually_ge_atTop U,low_count h b] with t q y
  exact ⟨q,fun _ => y⟩

def firstTime (f : ℝ → ℝ) (U : ℝ) :=
  if c : ∃ n : ℕ, Stress.effective f (2^n*U) ≤ 3/2 then 2^(Nat.find c)*U else U

theorem first_probe (h : HeatList f W) (p : 0 < U) : Probe f U (firstTime f U) := by
  unfold firstTime
  split
  · rename_i c
    refine ⟨le_mul_of_one_le_left p.le (one_le_pow₀ (by norm_num)),fun _ => Nat.find_spec c⟩
  rename_i c
  refine ⟨le_rfl,?_⟩
  rintro ⟨t,i,j⟩
  have e : unitWeight W 1 ≠ 1 := fun w => (constant_top h w (p.trans_le i)).not_ge j
  have w : Tendsto (fun n : ℕ => (2:ℝ)^n * U) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const p
  exact (c (w.eventually (low_count h e)).exists).elim

#print axioms constant_top
#print axioms eventual_probe
#print axioms first_probe

end YMCS.Marked.InfiniteBox.Cylinder
