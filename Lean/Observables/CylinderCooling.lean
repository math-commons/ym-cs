import CylinderFixed

/-!
# At fixed spatial periods the adjusted thermal trace always cools exponentially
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

def Cooling (Z₀ : Period → ℝ) (X Y z : ℝ) (d : ℕ) (μ C : ℝ) :=
  ∀ᶠ T : ℝ in atTop, ∀ U, T ≤ U →
    |Z (Stress.rect Z₀) z U X Y - d| ≤ C*exp (-μ*T)

lemma exp_fades (h : 0 < μ) (C : ℝ) :
    Tendsto (fun T : ℝ => C * exp (-μ*T)) atTop (𝓝 0) := by
  have r := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop h))).const_mul C
  rw [mul_zero] at r
  exact r.congr fun _ => by simp [neg_mul]

lemma mass_eq (x : 0 < X) (y : 0 < Y) (h : HeatList (fun t => Stress.rect Z₀ t X Y) W)
    (t : ℝ) : Z (Stress.rect Z₀) (log (W 0)/(X*Y)) t X Y =
      Stress.heatMass (fun s => Stress.rect Z₀ s X Y) W t := by
  rw [Stress.mass_log h,LimitRank.Z,LimitRank.excess]
  congr 2
  field_simp

theorem cool (x : 0 < X) (y : 0 < Y) (h : HeatList (fun t => Stress.rect Z₀ t X Y) W)
    (m : Stress.Edge W d) (v : Stress.Beyond W μ) :
    ∃ C, 0 < C ∧ Cooling Z₀ X Y (log (W 0)/(X*Y)) d μ C := by
  let f := fun t => Stress.rect Z₀ t X Y
  refine ⟨exp μ * Stress.effective f 1,mul_pos (exp_pos _) (exp_pos _),?_⟩
  filter_upwards [eventually_gt_atTop 1] with t p
  intro u e
  have b := zero_lt_one.trans p
  rw [mass_eq x y h,abs_of_nonneg (sub_nonneg.mpr (m.mass_lower h (b.trans_le e)))]
  have r := (Stress.mass_decrease h b e).trans (m.tail_bound h v p)
  rw [show -μ*(t-1) = μ+ -μ*t by ring,exp_add] at r
  unfold f
  linarith only [r]

theorem cooling (h : Stress.Regular Z₀) (x : 0 < X) (y : 0 < Y) :
    ∃ z d μ C, 0 < d ∧ 0 < μ ∧ 0 < C ∧ Cooling Z₀ X Y z d μ C := by
  obtain ⟨W,b⟩ := h.trace.lists x y
  obtain ⟨d,e⟩ := Stress.edge_exists b
  obtain ⟨μ,u,v⟩ := Stress.positive_separation b
  obtain ⟨C,p,r⟩ := cool x y b e v
  exact ⟨_,d,μ,C,e.1,u,p,r⟩

#print axioms exp_fades
#print axioms mass_eq
#print axioms cool
#print axioms cooling

end YMCS.Marked.InfiniteBox.Cylinder
