import MarkedGround

/-!
# The infinite cylinder value is the mean over the top thermal block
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

variable {c₀ : ℂ}

lemma ground_id (h : HeatList f W) (e : Stress.Edge W d) (v : Tendsto g atTop (𝓝 c₀))
    {b : ℂ} (a : ∀ T, R < T → ‖(heatMass f W T : ℂ) * g T - b‖^2 ≤
      |K| * (heatMass f W (2*T-R) - d)) : b = (d:ℂ)*c₀ := by
  have j : Tendsto (fun t : ℝ => 2*t-R) atTop atTop :=
    tendsto_atTop.mpr fun s => (eventually_ge_atTop ((s+R)/2)).mono fun _ w => by linarith
  have m := e.mass_limit h
  have w := le_of_tendsto_of_tendsto (((m.ofReal.mul v).sub_const b).norm.pow 2)
    (((m.comp j).sub_const (d:ℝ)).const_mul |K|)
    ((eventually_gt_atTop R).mono a)
  rw [sub_self,mul_zero,Complex.ofReal_natCast] at w
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith only [w]))).symm

theorem Expansion.cylinder_value {h : HeatList f W} {p : 0 < R}
    (a : Expansion h p g K) (e : Stress.Edge W d) (v : Tendsto g atTop (𝓝 c₀)) :
    ∃ y : SeriesSpace, ‖y‖^2 ≤ |K| ∧ groundValue y d = (d:ℂ)*c₀ ∧
      ∀ T, R < T → HasSum (markedTerm W y (T-R/2)) ((heatMass f W T : ℂ) * g T) ∧
        ‖(heatMass f W T : ℂ) * g T - (d:ℂ)*c₀‖^2 ≤
          |K| * (heatMass f W (2*T-R) - d) := by
  obtain ⟨y,b,t⟩ := a.ground e
  have w := ground_id h e v (fun T q => (t T q).2)
  rw [w] at t
  exact ⟨y,b,w,t⟩

#print axioms ground_id
#print axioms Expansion.cylinder_value

end YMCS.Marked.InfiniteBox.Cylinder
