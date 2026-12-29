import WilsonSpaceCommuteFull
/-!
# Spatial translations and real-time translations commute strongly
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)


include r

lemma shelf_packet (n : ℕ) (d : Date) :
    packet φ n d.val = probes u r ((Nat.unpair n).1,windows (Nat.unpair n).2,d) := by
  rw [probe_base,Nat.pair_unpair]

include m

theorem translation_hankel (v : Area) : Hankel φ (translation u r m v) := by
  intro p q s t c d e
  rw [shelf_packet u r p s,shelf_packet u r q t,shelf_packet u r p c,
    shelf_packet u r q d,translate,translate,probe_inner,probe_inner,e]

theorem commute (v : Area) (b : ℝ) (x : E) :
    translation u r m v (r.evolution b x) = r.evolution b (translation u r m v x) :=
  strong_commutation r (translation_hankel u r m v) b x

theorem spacetime_strong (x : E) :
    Continuous (fun y : Area × ℝ => translation u r m y.1 (r.evolution y.2 x)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have a : Continuous (fun z : Area × ℝ => r.evolution z.2 x) := (r.strong x).comp continuous_snd
  have c : Continuous (fun z : Area × ℝ => translation u r m z.1 (r.evolution y.2 x)) :=
    (spatial_strong u r m (r.evolution y.2 x)).comp continuous_fst
  have e := (tendsto_iff_dist_tendsto_zero.mp (a.continuousAt (x:=y))).add
    (tendsto_iff_dist_tendsto_zero.mp (c.continuousAt (x:=y)))
  rw [zero_add] at e
  refine squeeze_zero (fun _ => dist_nonneg) ?_ e
  intro z
  have d := dist_triangle (translation u r m z.1 (r.evolution z.2 x))
    (translation u r m z.1 (r.evolution y.2 x))
    (translation u r m y.1 (r.evolution y.2 x))
  rw [(translation u r m z.1).isometry.dist_eq] at d
  exact d

#print axioms translation_hankel
#print axioms commute
#print axioms spacetime_strong
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
