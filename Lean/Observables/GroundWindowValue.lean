import TripleBaseCriterion

/-!
# A single comparison using one square heat mass and two ground values
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

def ticket (V : Spectrum (Stress.rect P)) (K L : ℝ) :=
  entropy P V L + coefficient K * variation V L 0

lemma entropy_eq (V : Spectrum (Stress.rect P)) (p : 0 < L) :
    entropy P V L = Stress.rect P L L L - L * log (V.L L L 0) := by
  have h := (V.heat L L p p).top
  rw [entropy,Stress.heatMass,log_div (exp_pos _).ne' (rpow_pos_of_pos h _).ne',
    log_exp,log_rpow h]
  rfl

lemma ticket_shift (V : Spectrum (Stress.rect P)) (W : Spectrum (Stress.rect (slide P z)))
    (K : ℝ) (p : 0 < L) : ticket W K L = ticket V K L := by
  have h := top_shift V W p
  unfold topDensity at h
  field_simp at h
  rw [ticket,ticket,variation_shift V W p,entropy_eq W p,entropy_eq V p]
  simp only [Stress.rect,slide]
  simp [ObservationGrid.cell,massVol]
  linarith only [congrArg (fun x : ℝ => L*x) h]

lemma ground_control (V : Spectrum (Stress.rect P)) (p : 0 < L) :
    0 ≤ ground V (Pressure.pressure (Stress.rect P)) L ∧
    ground V (Pressure.pressure (Stress.rect P)) L ≤ 9/4 * variation V L 0 := by
  have b := Pressure.ground_interval V p
  rw [ground_eq V _ p]
  refine ⟨mul_nonneg b.1 (by positivity), (mul_le_mul_of_nonneg_right b.2
    (show 0 ≤ L^3 by positivity)).trans_eq ?_⟩
  simp only [variation,length,pow_zero,one_mul,topDensity]
  field_simp
  ring

lemma cube_nn (V : Spectrum (Stress.rect P)) (p : 0 < L) :
    0 ≤ cubeValue P (Pressure.pressure (Stress.rect P)) L := by
  have h := Pressure.pressure_le V.tr p p p
  unfold LimitRank.dens at h
  rw [le_div_iff₀ (by positivity)] at h
  unfold cubeValue
  linarith only [h]

#print axioms entropy_eq
#print axioms ticket_shift
#print axioms ground_control
#print axioms cube_nn

end YMCS.Five.Exterior.Slab.AlongTime.Window
