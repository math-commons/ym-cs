import EntropySeparation

/-!
# Explicit entropy thresholds on a square with time equal to half the spatial side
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

lemma entropy_defect (a : Regular P) (p : 0 < R) (y : 0 < H)
    (h : squareEntropy P R 1 ≤ log H) :
    Five.Exterior.Slab.defect (rect P) R ≤ 1 - H⁻¹ := by
  have g := section_convex a p
  have q : 0 < 2*R := by positivity
  have b := (entropy_bounds g p (force_at a.trace p q q).differentiableAt).1
  unfold squareEntropy at h
  rw [one_mul] at h
  have d := b.trans h
  rw [effective,log_exp] at d
  change 1 - exp (sectionLog P R (2*R) - 2*sectionLog P R R) ≤ 1 - H⁻¹
  apply sub_le_sub_left
  rw [← exp_log y,← exp_neg,exp_le_exp]
  linarith

theorem square_rate (a : Regular P) (w : Replicas.Profile k₀ P) (p : 0 < R)
    (h : squareEntropy P R 1 ≤ log (10/9)) :
    ∃ α, (1/10)/R < α ∧ Five.Exterior.Slab.Certified k₀ α := by
  have b := entropy_defect a p (by norm_num : (0:ℝ)<10/9) h
  norm_num at b
  exact ⟨_,Five.Exterior.Slab.Fourth.tenth p,
    (Five.Exterior.Slab.Fourth.at_1_10.start a.trace p b).certify a w⟩

theorem square_wider (a : Regular P) (w : Replicas.Profile k₀ P) (p : 0 < R)
    (h : squareEntropy P R 1 ≤ log (1000000/898242)) :
    Five.Exterior.Slab.Certified k₀ (Five.Exterior.Slab.Fourth.rate R 42 (104160611469/10^30)) := by
  have b := entropy_defect a p (by norm_num : (0:ℝ)<1000000/898242) h
  exact (Five.Exterior.Slab.Fourth.at_101758_1000000.start a.trace p
    (by norm_num at b ⊢;exact b)).certify a w

#print axioms entropy_defect
#print axioms square_rate
#print axioms square_wider

end YMCS.Marked.Stress.Time
