import EntropySteps

/-!
# An explicit family of rank-one tests on a single fixed square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}
variable {W₁ : Period → ℝ}
open InfiniteBox.Cylinder (Unsplit UniformSeparation crossSection grow_two Flat)
variable {sp : Five.Exterior.Spectrum (rect P)}

lemma cooled_defect (a : Regular P) (p : 0 < R) (d : Cooling x v)
    (h : squareEntropy P R (1/v) ≤ binary x) :
    Five.Exterior.Slab.defect (rect P) R ≤ 1/10 := by
  have q : 0 < 2*R := by positivity
  have u := one_pos.trans_le d.2.2.1
  obtain ⟨X,r⟩ := a.trace.lists q q
  change HeatList (sectionLog P R) X at r
  have b := cooled_mass r (section_convex a p) (show 0 < 1/v*R by positivity) d h
  rw [show 1/v*R*v=R by field_simp] at b
  have z : effective (sectionLog P R) R ≤ 10/9 := by
    rw [effective_eq r,div_le_iff₀ (mass_pos r q)]
    linarith only [b,mass_ge r q]
  unfold effective at z
  have l := (le_div_iff₀' (by norm_num : (0:ℝ)<9)).mp z
  have j := mul_le_mul_of_nonneg_right l
    (exp_pos (sectionLog P R (2*R) - 2*sectionLog P R R)).le
  rw [mul_assoc,← exp_add,show 2*sectionLog P R R-sectionLog P R (2*R)+
    (sectionLog P R (2*R)-2*sectionLog P R R)=0 by ring,exp_zero] at j
  change 1 - exp (sectionLog P R (2*R) - 2*sectionLog P R R) ≤ 1/10
  linarith only [j]

theorem cooled_rate (a : Regular P) (w : Replicas.Profile k₀ P) (p : 0 < R)
    (d : Cooling x v) (h : squareEntropy P R (1/v) ≤ binary x) :
    ∃ α, (1/10)/R < α ∧ Five.Exterior.Slab.Certified k₀ α :=
  ⟨_,Five.Exterior.Slab.Fourth.tenth p,
    (Five.Exterior.Slab.Fourth.at_1_10.start a.trace p (cooled_defect a p d h)).certify a w⟩

def ReadingAt (k₀ : ℕ) (R H v : ℝ) :=
  ∃ᶠ o in Thin.meshes 1 R (1/v), meter k₀ o ≤ log H

lemma ReadingAt.cap (h : ReadingAt k₀ R H v) (a : Regular P) (w : Replicas.Profile k₀ P)
    (p : 0 < R) (u : 0 < v) : squareEntropy P R (1/v) ≤ log H :=
  le_of_tendsto_of_frequently (meter_limit a w p (one_div_pos.mpr u)) h

lemma late_cap (a : Regular P) (w : Replicas.Profile k₀ P) (s : ThermalBound.Scalar k₀ 1)
    (d : Cooling x v) (b₀ : 1 < H) :
    ∀ᶠ R in atTop, squareEntropy P R (1/v) < log H ∧ ReadingAt k₀ R H v := by
  obtain ⟨_,_,n,μ,g,o,u,q,z⟩ := s
  obtain rfl : n = 1 := by omega
  have b := entropy_rate a w g z o q (by norm_num : (0:ℝ)<1/2) (by norm_num) (2*v)
  have y := log_pos b₀
  have j := (error_zero q (by norm_num : (1:ℝ)/2 < 1) (pref 1)).eventually (gt_mem_nhds y)
  have m := one_pos.trans_le d.2.2.1
  have r := one_div_pos.mpr m
  have l := tendsto_id.const_mul_atTop r
  filter_upwards [eventually_gt_atTop 0,l.eventually b,l.eventually j] with R p h e
  have z₀ : 2*v*(1/v*R) = 2*R := by field_simp
  have i : 1/v*R ≤ 2*R := by
    have k := mul_le_mul_of_nonneg_right ((div_le_one m).mpr d.2.2.1) p.le
    linarith only [k,p]
  have z₁ : 2*R ∈ Set.Icc (1/v*R) (2*v*(1/v*R)) := ⟨i,z₀.ge⟩
  have l₀ := (abs_le.mp (h _ ⟨le_rfl,i.trans z₀.ge⟩ _ z₁ _ z₁)).2.trans_lt e
  rw [Nat.cast_one,log_one,sub_zero] at l₀
  haveI := Thin.live one_pos p r
  exact ⟨l₀,((meter_limit a w p r).eventually (gt_mem_nhds l₀)).frequently.mono (fun _ y => y.le)⟩

#print axioms cooled_defect
#print axioms cooled_rate
#print axioms ReadingAt.cap
#print axioms late_cap

end YMCS.Marked.Stress.Time
