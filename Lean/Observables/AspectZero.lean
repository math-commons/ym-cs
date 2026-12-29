import AspectRecover

/-!
# A pressure-free criterion involving only consecutive square ground energies
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

def topSequence (sp : Spectrum F) (R : ℝ) (i : ℕ) := topDensity sp (length R i)

lemma top_anti (sp : Spectrum F) (u : 0 < R) : Antitone (topSequence sp R) := by
  intro i j h
  exact le_of_tendsto_of_tendsto (time_limit sp (long u j)) (time_limit sp (long u i))
    ((eventually_gt_atTop 0).mono fun _ p =>
      dens_anti sp.tr p (long u i) (long u i) le_rfl (longer u h) (longer u h))

def variation (sp : Spectrum F) (R : ℝ) (i : ℕ) :=
  let L := length R i
  L * (log (sp.L L L 0) - log (sp.L (3*L) (3*L) 0) / 9)

lemma variation_eq (sp : Spectrum F) (u : 0 < R) :
    variation sp R = drop R (topSequence sp R) := by
  funext i
  have p := long u i
  simp only [variation,drop,fall,topSequence,topDensity,later]
  field_simp
  ring

lemma variation_nn (sp : Spectrum F) (u : 0 < R) (i : ℕ) :
    0 ≤ variation sp R i := by
  rw [variation_eq sp u]
  exact drop_nn u (top_anti sp u) i

theorem variation_iff (V : Spectrum (Stress.rect P)) (p : 0 < g) (a : Candidate g k P)
    (u : 0 < R) : Summable (variation V R) ↔ StableRank P := by
  rw [variation_eq V u,recover_iff u (top_anti V u),← energy_iff V p a u]
  apply exists_congr
  intro z
  have e : error R (topSequence V R) z = fun n => ground V z (length R n) :=
    funext fun n => (ground_eq V z (long u n)).symm
  rw [e,EnergySeries]

#print axioms top_anti
#print axioms variation_eq
#print axioms variation_nn
#print axioms variation_iff

end YMCS.Five.Exterior.Slab.AlongTime
