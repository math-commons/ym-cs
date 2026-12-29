import AspectScalar

/-!
# Ground energy differences are independent of the volume counterterm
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

variable {Q : Period → ℝ} {r m j : ℕ} {q : Mesh 1}
variable {U : Spectrum (Stress.rect (relative P 1))} {W : Spectrum (Stress.rect Q)}
open Stencil

lemma density_shift (P : Period → ℝ) (z : ℝ) (i : 0 < L) (q : 0 < t) :
    dens (Stress.rect (slide P z)) t L L = dens (Stress.rect P) t L L + z := by
  simp [LimitRank.dens,Stress.rect,slide,massVol,ObservationGrid.cell]
  field_simp

lemma top_shift (V : Spectrum (Stress.rect P)) {z : ℝ}
    (W : Spectrum (Stress.rect (slide P z))) (i : 0 < L) :
    topDensity W L = topDensity V L + z :=
  tendsto_nhds_unique (time_limit W i)
    (((time_limit V i).add_const z).congr'
      ((eventually_gt_atTop 0).mono fun _ h => (density_shift P z i h).symm))

lemma variation_shift (V : Spectrum (Stress.rect P)) {z : ℝ}
    (W : Spectrum (Stress.rect (slide P z))) (u : 0 < R) :
    variation W R = variation V R := by
  rw [variation_eq V u,variation_eq W u]
  funext n
  rw [drop,drop,fall,fall,topSequence,topSequence,topSequence,topSequence,
    top_shift V W (long u _),top_shift V W (long u _)]
  ring

theorem normalized_iff (a : Candidate 1 k P) (U : Spectrum (Stress.rect (relative P 1)))
    (u : 0 < R) : Summable (variation U R) ↔ StableRank P := by
  obtain ⟨V⟩ := spectra (Band.raw_trace one_pos a)
  have e : variation U R = variation V R := variation_shift V (z:= -(P (refPeriod 1)/1^3)) U u
  rw [e]
  exact variation_iff V one_pos a u

#print axioms density_shift
#print axioms top_shift
#print axioms variation_shift
#print axioms normalized_iff

end YMCS.Five.Exterior.Slab.AlongTime
