import StripDecouple
/-!
# Transporting time histories and centered energy through reversal of the level
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}

lemma reverse_density (p : k < 0) (β : ℝ) (U : Torus.Field N) :
    density β k U = conj (density β k.natAbs U) := by
  rw [density,density,determinant,determinant,if_pos p,if_neg (by omega :
    ¬(k.natAbs:ℤ) < 0),Int.natAbs_natCast,map_mul,Complex.conj_ofReal,map_pow]
  rfl

lemma reverse_mean (p : k < 0) (β : ℝ) (Y : Torus.Field N → ℂ) :
    expectation β k Y = conj (expectation β k.natAbs (fun U => conj (Y U))) := by
  rw [expectation,expectation,Torus.Z,Torus.Z,map_div₀,← integral_conj,← integral_conj]
  simp only [map_mul,Complex.conj_conj,reverse_density p]

lemma same_source (p : k < 0) (β : ℝ) (U : Torus.Field N) :
    source k β U = source k.natAbs β U := by
  have v : energySum k N β = energySum k.natAbs N β := by
    unfold energySum
    refine sum_congr rfl fun e _ => ?_
    rw [Flow.mean,Flow.mean,reverse_mean p]
    simp only [Complex.conj_re,Complex.conj_ofReal]
  rw [Physical.source,Physical.source,centeredEnergy,centeredEnergy,v]

def bar (Y : Layer N 2) : Layer N 2 where
  atSite := Y.atSite
  fn U := conj (Y.fn U)
  cont := Complex.continuous_conj.comp Y.cont
  bound U := by rw [Complex.norm_conj]; exact Y.bound U
  depends U V h := congrArg _ (Y.depends _ _ h)

lemma bar_dates (A : History N) : dates (A.map bar) = dates A := by
  simp only [dates,List.map_map]
  rfl

lemma bar_eval (A : History N) (U : Torus.Field N) :
    Layer.eval (A.map bar) U = conj (Layer.eval A U) := by
  induction A with
  | nil => simp
  | cons y A ih =>
    rw [List.map_cons,Layer.cons,Layer.cons,map_mul,ih]
    rfl

theorem uniform (q : Family lmt W b₀ L) (k : ℤ) (m : ℕ) (a : 0 < δ) :
    ∀ᶠ i in lmt, ∀ A : History (W i), (dates A).card ≤ m →
      ‖Seam.probe (b₀ i) k (Seam.witness A) (Seam.total (W i) (b₀ i) k)‖ < δ := by
  filter_upwards [all_dates q k.natAbs m a] with i h A f
  by_cases p : k < 0
  · change ‖expectation (b₀ i) k (fun U => Layer.eval A U * source k (b₀ i) U)‖ < δ
    rw [reverse_mean p,Complex.norm_conj]
    simp only [map_mul,← bar_eval,same_source p]
    have z (U : Torus.Field (W i)) : conj (source k.natAbs (b₀ i) U) =
        source k.natAbs (b₀ i) U := Complex.conj_ofReal _
    simp only [z]
    exact h (A.map bar) (by rwa [bar_dates])
  have v := h A f
  unfold correlation at v
  rwa [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt p)] at v

#print axioms reverse_density
#print axioms reverse_mean
#print axioms same_source
#print axioms bar_eval
#print axioms uniform

end YMCS.Marked.FiniteLevel.Flow.Strips
