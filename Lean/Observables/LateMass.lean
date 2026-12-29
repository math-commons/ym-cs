import LateFixed

/-!
# A bound on the cost of any later observation period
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}

lemma price_nn (h : HeatList (fun t => Stress.rect Z₀ t X Y) W)
    (t : 0 < T) (s : 0 < U) : 0 ≤ LengthChange.factor Z₀ X Y T U := by
  have j := (Five.heat_convex h).2 (Set.mem_Ioi.mpr t) (Set.mem_Ioi.mpr s)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show 1/2*T+1/2*U=(T+U)/2 by ring] at j
  rw [LengthChange.factor,sub_nonneg,one_le_exp_iff]
  linarith only [j]

theorem price_ratio (h : HeatList (fun t => Stress.rect Z₀ t X Y) W)
    (x : 0 < X) (y : 0 < Y) (t : 0 < T) (s : T ≤ U) :
    LengthChange.factor Z₀ X Y T (U+(U-T)) ≤
      Stress.heatMass (fun t => Stress.rect Z₀ t X Y) W T /
      Stress.heatMass (fun t => Stress.rect Z₀ t X Y) W U - 1 := by
  have j := t.trans_le s
  rw [BoxControl.ratio_identity _ _ _ _ _ (log (W 0)/(X*Y)),
    show (T+(U+(U-T)))/2=U by ring,mass_eq x y h,mass_eq x y h,mass_eq x y h]
  refine sub_le_sub ?_ le_rfl
  rw [sq,← div_div,div_le_div_iff_of_pos_right (Stress.mass_pos h j)]
  exact (div_le_iff₀ (Stress.mass_pos h j)).mpr
    (mul_le_mul_of_nonneg_left (Stress.mass_decrease h j
      (le_add_of_nonneg_right (sub_nonneg.mpr s))) (Stress.mass_pos h t).le)

theorem price_mass (h : HeatList (fun t => Stress.rect Z₀ t X Y) W)
    (x : 0 < X) (y : 0 < Y) (t : 0 < T) (s : T ≤ U) :
    LengthChange.factor Z₀ X Y T (U+(U-T)) ≤
      Stress.heatMass (fun t => Stress.rect Z₀ t X Y) W T - 1 :=
  (price_ratio h x y t s).trans (sub_le_sub
    (div_le_self (Stress.mass_pos h t).le (Stress.mass_ge h (t.trans_le s))) le_rfl)

#print axioms price_nn
#print axioms price_ratio
#print axioms price_mass

end YMCS.Marked.InfiniteBox.Cylinder
