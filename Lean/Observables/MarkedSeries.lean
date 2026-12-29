import MarkedKeep

/-!
# The signed thermal series and a bound on every truncation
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

def markedTerm (W : ℕ → ℝ) (y : SeriesSpace) (t : ℝ) (i : ℕ) :=
  ((unitWeight W i ^ t : ℝ) : ℂ) * conj (y i)

def Partial (W : ℕ → ℝ) (y : SeriesSpace) (d : ℕ) (t : ℝ) :=
  ∑ i ∈ range d, markedTerm W y t i

def leftOver (f : ℝ → ℝ) (W : ℕ → ℝ) (d : ℕ) (t : ℝ) :=
  heatMass f W t - (∑ i ∈ range d, unitWeight W i ^ t)

lemma truncated (h : HeatList f W) (t : 0 < T) (y : SeriesSpace) (d : ℕ) :
    ‖⟪y,heatVector h t⟫_ℂ - Partial W y d T‖^2 ≤
      ‖y‖^2 * leftOver f W d (T+T) := by
  have a : Partial W y d T = ⟪y,keep d (heatVector h t)⟫_ℂ := by
    rw [keep_inner]
    rfl
  rw [a,← _root_.inner_sub_right]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq ?_
  rw [mul_pow,heat_remainder]
  rfl

theorem Expansion.series {h : HeatList f W} {p : 0 < R} (a : Expansion h p g K) :
    ∃ y : SeriesSpace, ‖y‖^2 ≤ |K| ∧ ∀ T, R < T →
      HasSum (markedTerm W y (T-R/2)) ((heatMass f W T : ℂ) * g T) ∧
      ∀ d, ‖(heatMass f W T : ℂ) * g T - Partial W y d (T-R/2)‖^2 ≤
        ‖y‖^2 * leftOver f W d (2*T-R) := by
  obtain ⟨y,b,e⟩ := a
  refine ⟨y,b,fun t q => ?_⟩
  rw [← e t q]
  constructor
  · refine (lp.hasSum_inner (𝕜:=ℂ) y (heatVector h (positive_time p q))).congr_fun fun i => ?_
    rw [RCLike.inner_apply]
    rfl
  intro d
  rw [show 2*t-R = t-R/2+(t-R/2) by ring]
  exact truncated h (positive_time p q) y d

#print axioms truncated
#print axioms Expansion.series

end YMCS.Marked.InfiniteBox.Cylinder
