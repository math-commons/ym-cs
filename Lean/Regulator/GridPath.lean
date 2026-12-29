import PhysicalTerminal
import RealEntry
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Real
variable {N : Shape} {W : Laws N} {X Y : Laws M} {g : Test M}
    {R : Field M → ℝ} {p : Budget} {B D : ℝ}

open YMCS.Vertices

/-- Scale changes and domains are attached to consecutive compact
integrations. There is no array of unidentified partition functions. -/
inductive Path {N M : Shape} (p : Budget) (W : Laws N) (X Y : Laws M) (F : ℝ) :
    {S : Shape} → Laws S → Laws S → ℝ → Prop where
  | here : Path p W X Y F X Y F
  | next {l : ℕ+} {S : Shape} [LinearOrder (Free l S)]
      {I J : Laws (fine l S)} {τ : ℝ} {A : Field (fine l S) → ℝ}
      {H : Form (Slice.bare l S τ A 1 1)} {P : Parameters} {a G B : ℝ}
      {D : Window l S}
      (before : Path p W X Y F I J G) (hs : 0 ≤ heat τ P.t)
      (h : p.large B) (growth : (1+p.a)*B ≤ G)
      (j : Identifies D H P.t (P.δ/P.t)) (f : FourSources J H P (a*B))
      (ha : 0 < a) (n : (Fintype.card (Site S) : ℝ) = p.v*B^3)
      (b : 5/2 * multiplicity l ≤ p.C * a^2)
      (c : Checks W I J (D.cut.fail hs) (p.K + p.L*p.v*G) (p.d*G)) :
      Path p W X Y F (I.out (Cut.whole l S) hs) (J.out D.cut hs) B
  | real {l : ℕ+} {S : Shape} [LinearOrder (Free l S)]
      {I J : Laws (fine l S)} {τ : ℝ} {P : Parameters} {G B : ℝ} {D : Window l S}
      (before : Path p W X Y F I J G) (hs : 0 ≤ heat τ P.t)
      (h : p.large B) (growth : (1+p.a)*B ≤ G)
      (data : RealEntry p J D P τ G B)
      (c : Checks W I J (D.cut.fail hs) (p.K + p.L*p.v*G) (p.d*G)) :
      Path p W X Y F (I.out (Cut.whole l S) hs) (J.out D.cut hs) B

namespace Path
variable {S : Shape} {I J : Laws S} {F : ℝ}

theorem continue_grid (d : Path p W X Y F I J B) (r : Grid p W X Y F) :
    Grid p W I J B ∧ reserve p W Y F ≤ reserve p W J B := by
  induction d with
  | here => exact ⟨r,le_rfl⟩
  | next _ hs h m j f a n b c ih =>
    have k := ih.1.step hs h m j f a n b c
    exact ⟨k.1,ih.2.trans k.2⟩
  | real _ hs h m j c ih =>
    have k := ih.1.real_step hs h m j c
    exact ⟨k.1,ih.2.trans k.2⟩

theorem from_start {β : ℝ} {k : ℤ}
    (d : Path p (Laws.start N β k) (Laws.start N β k) (Laws.start N β k) β X Y F)
    (h : p.large β) : Grid p (Laws.start N β k) X Y F :=
  (d.continue_grid (Grid.start _ _ _ h)).1

theorem calibration (d : Path p W X Y F I J B) (r : Grid p W X Y F)
    (t : Terminal p W I J B) :
    0 < ‖W.trace‖ ∧ log (W.scale Y / ‖W.trace‖) ≤ log (11/7) + 2*p.R/B + p.C/p.a*p.v*F := by
  have v := d.continue_grid r
  have a := t.calibrate v.1
  have k := log_le_log (Laws.scale_pos r.positive _) a.2
  rw [log_mul (by norm_num : (11:ℝ)/7 ≠ 0) a.1.ne'] at k
  rw [log_div (Laws.scale_pos r.positive _).ne' a.1.ne']
  have u := v.2
  unfold reserve Budget.fee at u
  refine ⟨a.1,?_⟩
  linarith only [u,k,
    mul_nonneg (mul_nonneg (div_nonneg p.cost p.ap.le) p.vol) v.1.large.1.le,
    div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.residual) r.large.1.le]

end Path

end
end YMCS.Torus.Vacuum.Comparison
