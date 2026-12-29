import EntropySquare

/-!
# The exact rank-one test has fixed aspect and covers an adjacent signed pair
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

def Consecutive (k₀ : ℕ) (R : ℝ) :=
  ∃ᶠ o in Thin.meshes 1 R 1, meter k₀ o ≤ log (10/9)

lemma Consecutive.bound (h : Consecutive k₀ R) (a : Regular P) (w : Replicas.Profile k₀ P)
    (p : 0 < R) : squareEntropy P R 1 ≤ log (10/9) :=
  le_of_tendsto_of_frequently (meter_limit a w p one_pos) h

lemma scalar_late (a : Regular P) (w : Replicas.Profile k₀ P) (s : ThermalBound.Scalar k₀ 1) :
    ∀ᶠ R in atTop, squareEntropy P R 1 < log (10/9) ∧ Consecutive k₀ R := by
  obtain ⟨_,_,n,μ,g,o,u,q,v⟩ := s
  obtain rfl : n = 1 := by omega
  have b := entropy_rate a w g v o q (by norm_num : (0:ℝ)<1/2) (by norm_num) 2
  have j := (error_zero q (by norm_num : (1:ℝ)/2 < 1) (pref 1)).eventually
    (gt_mem_nhds (log_pos (by norm_num : (1:ℝ)<10/9)))
  filter_upwards [eventually_gt_atTop 0,b,j] with R p h y
  have z : 2*R ∈ Set.Icc R (2*R) := ⟨by linarith,le_rfl⟩
  have e := (abs_le.mp (h R ⟨le_rfl,z.1⟩ _ z _ z)).2.trans_lt y
  rw [Nat.cast_one,log_one,sub_zero] at e
  have g₀ : squareEntropy P R 1 < log (10/9) := by
    rw [squareEntropy,one_mul]
    exact e
  haveI := Thin.live one_pos p one_pos
  exact ⟨g₀,((meter_limit a w p one_pos).eventually (gt_mem_nhds g₀)).frequently.mono
    (fun _ z => z.le)⟩

theorem one_iff (a : Regular P) (w : Replicas.Profile k₀ P) :
    (ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ Consecutive k₀ R) ∧
    (ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ squareEntropy P R 1 ≤ log (10/9)) ∧
    (ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ budget P R 1 (10/9)) := by
  have f : (∃ R, 0 < R ∧ Consecutive k₀ R) → ∃ R, 0 < R ∧ squareEntropy P R 1 ≤ log (10/9) := by
    rintro ⟨R,p,s⟩
    exact ⟨R,p,s.bound a w p⟩
  have g : (∃ R, 0 < R ∧ squareEntropy P R 1 ≤ log (10/9)) → ThermalBound.Scalar k₀ 1 := by
    rintro ⟨R,p,h⟩
    obtain ⟨_,_,v⟩ := square_rate a w p h
    exact v.2.1
  have v : ThermalBound.Scalar k₀ 1 → ∃ R, 0 < R ∧ Consecutive k₀ R := by
    intro h
    obtain ⟨R,p,_,e⟩ := ((eventually_gt_atTop 0).and (scalar_late a w h)).exists
    exact ⟨R,p,e⟩
  have s := Iff.intro (f ∘ v) g
  refine ⟨⟨v,g ∘ f⟩,s,s.trans (exists_congr fun R => and_congr_right fun p => ?_)⟩
  exact (budget_iff a p one_pos).symm

#print axioms Consecutive.bound
#print axioms scalar_late
#print axioms one_iff

end YMCS.Marked.Stress.Time
