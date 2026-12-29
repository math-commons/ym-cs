import CylinderGap

/-!
# Recover the logarithmic bound and control the heat mass in the low band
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

lemma uniform_log (a : Fast (Stress.rect Z₀) z d C μ) (p : 0 < d) (b : 0 < μ) :
    Uniform (Stress.rect Z₀) z (log d) := by
  intro K ε e
  have q : 0 < (d:ℝ) := by exact_mod_cast p
  obtain ⟨δ,i,j⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log q.ne') ε e
  filter_upwards [a K,(exp_fades b C).eventually (gt_mem_nhds i)] with L h g
  intro t ht x hx y hy
  have m := j (x:=Z (Stress.rect Z₀) z t x y)
    (by rw [Real.dist_eq];exact (h _ ht _ hx _ hy).trans_lt g)
  rwa [Real.dist_eq,LimitRank.Z,log_exp] at m

lemma effective_upper {A B : ℝ} (p : 0 < d) (h : δ ≤ d/2) (b : 0 < B)
    (i : |A-d| ≤ δ) (j : |B-d| ≤ δ) : A^2/B ≤ d+7*δ := by
  have k := (abs_nonneg _).trans i
  have e := abs_le.mp i
  have f := abs_le.mp j
  have r : 0 < (d:ℝ) := by exact_mod_cast p
  rw [div_le_iff₀ b]
  refine le_trans (pow_le_pow_left₀ (by linarith) (by linarith : A ≤ d+δ) 2) ?_
  linarith only [mul_le_mul_of_nonneg_left (show d-δ ≤ B by linarith)
    (show 0 ≤ (d:ℝ)+7*δ by positivity),mul_le_mul_of_nonneg_right h k]

lemma mass_upper (h : HeatList (fun t => Stress.rect Z₀ t X Y) W) (p : 0 < d)
    (t : 0 < T) (b : δ ≤ d/2)
    (a : |Z (Stress.rect Z₀) z T X Y-d| ≤ δ)
    (c : |Z (Stress.rect Z₀) z (2*T) X Y-d| ≤ δ) :
    Stress.heatMass (fun t => Stress.rect Z₀ t X Y) W T ≤ d+7*δ := by
  refine (Stress.effective_ge h t).trans (le_trans ?_ (effective_upper p b (exp_pos _) a c))
  apply le_of_eq
  simp only [Stress.effective,LimitRank.Z]
  rw [sq,← exp_add,← exp_sub]
  simp only [LimitRank.excess]
  congr 1
  ring

#print axioms uniform_log
#print axioms effective_upper
#print axioms mass_upper

end YMCS.Marked.InfiniteBox.Cylinder
