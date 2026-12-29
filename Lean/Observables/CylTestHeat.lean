import CylTestPoint

/-!
# One effective-rank comparison bounds all excited weights at fixed spatial periods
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
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)
variable {S : Base} {R θ τ α : ℝ}
open Stress (effective heatMass)

lemma block_edge (h : HeatList f W) (a : Flat W d) (v : 0 < T)
    (b : effective f T < d+1) : Stress.Edge W d := by
  obtain ⟨r,e⟩ := Stress.edge_exists h
  have i : d ≤ r := le_of_not_gt fun g => e.2.1.ne (a r g)
  have j : (r:ℝ) < d+1 := (e.mass_lower h v).trans_lt ((Stress.effective_ge h v).trans_lt b)
  have y : r < d+1 := by exact_mod_cast j
  rwa [show d = r by omega]

lemma tail_cutoff (h : HeatList f W) (m : Stress.Edge W d) (v : 0 < T)
    (q : 0 < θ) (e : θ < 1) (b : effective f T < threshold d θ) :
    heatMass f W T < d+θ := by
  have a := (Stress.effective_ge h v).trans_lt (b.trans (threshold_lt m.1 e))
  rw [m.split h v,add_lt_add_iff_left] at a ⊢
  by_contra! k
  exact b.not_ge ((threshold_mono m.1 q.le k a.le).trans (tail_comparison h m v))

def testRate (θ T : ℝ) := -log θ/T

lemma testRate_pos (q : 0 < θ) (e : θ < 1) (v : 0 < T) : 0 < testRate θ T :=
  div_pos (neg_pos.mpr (log_neg q e)) v

lemma beyond_of_tail (h : HeatList f W) (m : Stress.Edge W d) (v : 0 < T)
    (q : 0 < θ) (b : heatMass f W T < d+θ) : Stress.Beyond W (testRate θ T) := by
  intro i p
  have w := Real.rpow_le_rpow (Stress.unit_bounds h i).1
    (div_le_div_of_nonneg_right (h.2.1 (m.minimal p)) h.top.le) v.le
  rw [Stress.unit_exp h p.1] at w
  change _ ≤ Stress.unitWeight W d ^ T at w
  have x : exp (-Stress.jump W i*T) < θ := by linarith only [w,m.floor h v,b]
  rw [← exp_log q,exp_lt_exp] at x
  rw [testRate,div_le_iff₀ v]
  linarith only [x]

theorem block_test (h : HeatList f W) (a : Flat W d) (p : 0 < d) (v : 0 < T)
    (q : 0 < θ) (e : θ < 1) (b : effective f T < threshold d θ) :
    Stress.Edge W d ∧ heatMass f W T < d+θ ∧ Stress.Beyond W (testRate θ T) := by
  have m := block_edge h a v (b.trans (threshold_lt p e))
  have j := tail_cutoff h m v q e b
  exact ⟨m,j,beyond_of_tail h m v q j⟩

#print axioms block_edge
#print axioms tail_cutoff
#print axioms testRate_pos
#print axioms beyond_of_tail
#print axioms block_test

end YMCS.Marked.InfiniteBox.Cylinder
