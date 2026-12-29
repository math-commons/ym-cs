import MarkedSeries

/-!
# The first d coefficients and the finite-period error at a ground edge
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

def groundValue (y : SeriesSpace) (d : ℕ) := ∑ i ∈ range d, conj (y i)

lemma top_unit (h : HeatList f W) (e : Stress.Edge W d) {i : ℕ} (b : i < d) :
    unitWeight W i = 1 := by
  rw [unitWeight,e.2.2 _ b,div_self h.top.ne']

lemma ground_partial (h : HeatList f W) (e : Stress.Edge W d) (y : SeriesSpace) (t : ℝ) :
    Partial W y d t = groundValue y d := by
  refine sum_congr rfl fun i b => ?_
  rw [markedTerm,top_unit h e (mem_range.mp b),one_rpow,Complex.ofReal_one,one_mul]

lemma ground_remainder (h : HeatList f W) (e : Stress.Edge W d) (t : ℝ) :
    leftOver f W d t = heatMass f W t - d := by
  have a : (∑ i ∈ range d, unitWeight W i ^ t) = (d:ℝ) := by
    calc
      _ = ∑ _i ∈ range d, (1:ℝ) := sum_congr rfl fun i b => by
        rw [top_unit h e (mem_range.mp b),one_rpow]
      _ = _ := by simp
  rw [leftOver,a]

theorem Expansion.ground {h : HeatList f W} {p : 0 < R} (a : Expansion h p g K)
    (e : Stress.Edge W d) :
    ∃ y : SeriesSpace, ‖y‖^2 ≤ |K| ∧ ∀ T, R < T →
      HasSum (markedTerm W y (T-R/2)) ((heatMass f W T : ℂ) * g T) ∧
      ‖(heatMass f W T : ℂ) * g T - groundValue y d‖^2 ≤
        |K| * (heatMass f W (2*T-R) - d) := by
  obtain ⟨y,b,t⟩ := a.series
  refine ⟨y,b,fun T q => ⟨(t T q).1,?_⟩⟩
  have w := (t T q).2 d
  rw [ground_partial h e,ground_remainder h e] at w
  exact w.trans (mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (e.mass_lower h (by linarith))))

#print axioms top_unit
#print axioms ground_partial
#print axioms ground_remainder
#print axioms Expansion.ground

end YMCS.Marked.InfiniteBox.Cylinder
