import TwoReadProbe

/-!
# Uniform bound for a two-level approximation using one extra measurement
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

lemma line_near {a b : ℂ} (h : HeatList f W) (p : 0 < U) (k : heatMass f W U ≤ 3)
    (j : U ≤ T) (v : dist (g T) c₀ ≤ δ)
    (t : ‖(heatMass f W T : ℂ)*(g T-c₀) - (a + ((unitWeight W 1 ^ T : ℝ):ℂ)*b)‖ ≤ ε) :
    ‖a + ((unitWeight W 1 ^ T : ℝ):ℂ)*b‖ ≤ ε + 3*δ := by
  let x := (heatMass f W T : ℂ)*(g T-c₀)
  have e : ‖x‖ ≤ 3*δ := by
    rw [dist_eq_norm] at v
    unfold x
    have b := (Stress.mass_pos h (p.trans_le j)).le
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg b]
    exact mul_le_mul ((Stress.mass_decrease h p j).trans k) v (norm_nonneg _) (by norm_num)
  have w := norm_sub_norm_le (a + ((unitWeight W 1 ^ T : ℝ):ℂ)*b) x
  rw [norm_sub_rev] at w
  exact sub_le_iff_le_add.mp (w.trans t) |>.trans (add_le_add le_rfl e)

theorem ControlledLine.bound (b : ControlledLine f W g c₀ U ε)
    (h : HeatList f W) (p : 0 < U) (k : heatMass f W U ≤ 3)
    (i : 3/4 ≤ unitWeight W 1 ^ U) (j : Probe f U V)
    (a : dist (g U) c₀ ≤ δ) (e : dist (g V) c₀ ≤ δ) (t : U ≤ T) :
    dist (g T) c₀ ≤ ε + 9*(ε+3*δ) := by
  obtain ⟨A,B,w⟩ := b
  have r := line_near h p k le_rfl a (w U le_rfl)
  have s : ‖A + ((unitWeight W 1 ^ T : ℝ):ℂ)*B‖ ≤ 9*(ε+3*δ) := by
    by_cases q : unitWeight W 1 = 1
    · rw [q,one_rpow] at r ⊢
      exact r.trans (by linarith only [r,norm_nonneg (A + ((1:ℝ):ℂ)*B)])
    have u := unit_bounds h 1
    exact line_bound A B i (rpow_le_one u.1 u.2 p.le) (j.small h p q) r
      (line_near h p k j.1 e (w V j.1)) (rpow_nonneg u.1 _) (rpow_le_one u.1 u.2 (p.le.trans t))
  have z := norm_sub_norm_le ((heatMass f W T : ℂ)*(g T-c₀))
    (A + ((unitWeight W 1 ^ T : ℝ):ℂ)*B)
  have l := (sub_le_iff_le_add.mp (z.trans (w T t))).trans (add_le_add le_rfl s)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Stress.mass_pos h (p.trans_le t)).le] at l
  rw [dist_eq_norm]
  exact (le_mul_of_one_le_left (norm_nonneg _) (Stress.mass_ge h (p.trans_le t))).trans l

#print axioms line_near
#print axioms ControlledLine.bound

end YMCS.Marked.InfiniteBox.Cylinder
