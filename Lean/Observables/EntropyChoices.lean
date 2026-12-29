import EntropyConstants

/-!
# Exact rank-one criteria for all admissible time ratios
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

lemma Admissible.pos (d : Admissible v H) : 0 < v := by
  obtain ⟨_,x,b,_⟩ := d
  exact one_pos.trans_le b.2.2.1

lemma Cooling.admissible (d : Cooling x v) : Admissible v (exp (binary x)) := by
  have z := binary_pos (show 0 < x by linarith [d.1]) d.2.1
  exact ⟨one_lt_exp_iff.mpr z,x,d,(log_exp _).le⟩

theorem reading_power (k₀ : ℕ) (R : ℝ) (d : Admissible v H) :
    ReadingAt k₀ R H v ↔ ∃ᶠ o in Thin.meshes 1 R (1/v),
      let m := size o 2
      let Z := value (beta 1 o.a) (k₀:ℤ) (size o 0) (size o 1)
      Z m ^ (m+1) ≤ H * Z (m+1)^m := by
  unfold ReadingAt
  simp only [meter_at_most _ _ (one_pos.trans d.1)]

theorem choices_iff (a : Regular P) (w : Replicas.Profile k₀ P) (d : Admissible v H) :
    (ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ ReadingAt k₀ R H v) ∧
    (ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ squareEntropy P R (1/v) ≤ log H) ∧
    (ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ budget P R (1/v) H) := by
  have m := d.pos
  obtain ⟨b,x,j,u⟩ := d
  have f : (∃ R, 0 < R ∧ ReadingAt k₀ R H v) → ∃ R, 0 < R ∧ squareEntropy P R (1/v) ≤ log H := by
    rintro ⟨R,p,s⟩
    exact ⟨R,p,s.cap a w p m⟩
  have g : (∃ R, 0 < R ∧ squareEntropy P R (1/v) ≤ log H) → ThermalBound.Scalar k₀ 1 := by
    rintro ⟨R,p,h⟩
    obtain ⟨_,_,q⟩ := cooled_rate a w p j (h.trans u)
    exact q.2.1
  have z : ThermalBound.Scalar k₀ 1 → ∃ R, 0 < R ∧ ReadingAt k₀ R H v := by
    intro h
    obtain ⟨R,p,_,e⟩ := ((eventually_gt_atTop 0).and (late_cap a w h j b)).exists
    exact ⟨R,p,e⟩
  have s := Iff.intro (f ∘ z) g
  refine ⟨⟨z,g ∘ f⟩,s,s.trans (exists_congr fun R => and_congr_right fun p => ?_)⟩
  exact (budget_iff a p (one_div_pos.mpr m)).symm

theorem adjacent_rank (k₀ : ℕ) (d : Admissible v H) :
    ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ ReadingAt k₀ R H v := by
  obtain ⟨_,a,w⟩ := Stress.actual k₀
  exact (choices_iff a w d).1

#print axioms Admissible.pos
#print axioms Cooling.admissible
#print axioms reading_power
#print axioms choices_iff
#print axioms adjacent_rank

end YMCS.Marked.Stress.Time
