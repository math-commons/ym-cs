import EntropyInteger

/-!
# One integrated entropy test for a uniform separation above the true ground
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

def Below (P : Period → ℝ) (n : ℕ) :=
  ∀ K : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x y, crossSection m K x y →
    over (fun s => rect P s x y) (2*m) < tolerance n

lemma below_flat (a : Regular P) (w : Replicas.Profile k P)
    (v : Fast (rect P) z n A₀ μ) (o : 0 < n) (q : 0 < μ)
    (sp : Five.Exterior.Spectrum (rect P)) (K₀ : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ x y, crossSection m K₀ x y →
      (over (fun s => rect P s x y) (2*m) < tolerance n ↔ Flat (sp.L x y) n) := by
  have g := defect_rate a w w v o q (by norm_num : (0:ℝ) < 1/2) (by norm_num) K₀
  have r := (error_zero q (by norm_num : (1:ℝ)/2 < 1) A₀).eventually
    (gt_mem_nhds (tolerance_pos o))
  filter_upwards [grow_two.eventually g,grow_two.eventually r,
    grow_two.eventually (eventually_gt_atTop 0)] with m b u h x y j
  have e := sp.heat x y (h.trans_le j.1.1) (h.trans_le j.2.1)
  have z := counted e
  have p := b _ ⟨le_rfl,j.1.1.trans j.1.2⟩ x j.1 y j.2 _ e _ z
  exact detects z (p.trans_lt u)

theorem separation (a : Regular P) (w : Replicas.Profile k P)
    (v : Fast (rect P) z n A₀ μ) (o : 0 < n) (q : 0 < μ) (e : 0 < A₀)
    (sp : Five.Exterior.Spectrum (rect P)) :
    Below P n ↔ ∃ σ, 0 < σ ∧ UniformSeparation sp σ := by
  rw [← InfiniteBox.Cylinder.choice sp v o q e]
  constructor
  · intro h K
    filter_upwards [h K,below_flat a w v o q sp K] with m b g x y j
    exact (g x y j).mp (b x y j)
  intro h K
  filter_upwards [h K,below_flat a w v o q sp K] with m b g x y j
  exact (g x y j).mpr (b x y j)

#print axioms below_flat
#print axioms separation

end YMCS.Marked.Stress.Time
