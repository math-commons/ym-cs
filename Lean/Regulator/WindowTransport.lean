import MaskIncome
import ChooseRoom
import CoarseTuning
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)


open MeasureTheory
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Vertices Comparison
open Forest (LawIndex component)
variable {w : Ledger} {S : Scale l m H} (R : Room P w S d δ)
  (T : Parameters)
  {G : Dens (fine l M)}
  (hp : pays w.rate.le w.K G)
  (root : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (tr : ReadsRoots E (halfWidth s*d) (m/2) (H+m/2) (j.matrix d) V)
  (hb : 0 < β) (hm : 0 < m) (hh : 0 < H) (hl : 2 ≤ l.val)
  (step : β*T.t^2 = (l.val:ℝ))
  (tu : TwoFields.Coarse.Ready S (totalFee w.K s.bound) T)
  {D₀ : Window l M} {I : Laws (fine l M)} {c : ℂ}
  (i : LawIndex) (reg : I.Regular) (e : income A (component I i) w.ρ c G)
  {w₀ : Allowance} (domain : WindowStep w₀ s.next E D₀ T.t T.δ)
  (heat₀ : 0 ≤ heat τ T.t)

structure Gain where
  out : Ledger
  κ : ℝ
  cap : ℝ
  kp : 0 < κ
  cp : 0 < cap

def Transports (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (w₀ : Allowance) (s : Layer t)
    (w : Ledger) (r₀ : Gain) :=
  InsideDisk s.next r₀.out.ρ ∧
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
    {B E : Branch l M β τ A} {I : Laws (fine l M)},
    Ready τ hr w₀ β C A → Carries hr t s C B E →
    I.Regular → HasLog w A I →
    ∀ {D₀ : Window l M} {ε δ : ℝ}, 0 < ε → ε ≤ δ → δ ≤ r₀.cap →
    β*ε^2 = (l.val:ℝ) → WindowStep w₀ s.next E D₀ ε δ → ∀ h : 0 ≤ heat τ ε,
      HasLog r₀.out E.output (I.out D₀.cut h) ∧
      MaskedLogs r₀.out.rate.le r₀.κ r₀.out.ρ ε δ E I

theorem pass (p : 0 < t) (a : t ≤ 1/2) (R : Room P w S d δ)
    (hm : 0 < m) (hh : 0 < H) (hl : 2 ≤ l.val) (w₀ : Allowance) (ht : 0 < τ) (n : Coercive l τ m H) :
    ∃ v, Transports l τ g.le w₀ s w v := by
  obtain ⟨κ,ε,k,z,u₀⟩ := TwoFields.Coarse.prepare S (totalFee w.K s.bound)
  refine ⟨⟨R.next p,κ,min κ ε,k,lt_min k z⟩,P.contained p R.fits.1 R.fits.2.1,?_⟩
  intro M β C A B E I v c i f D₀ y r₀ hp le mx units fit h₀
  obtain ⟨T,good,rfl,rfl,rfl⟩ := u₀ hp (le.trans (le_min_iff.mp mx).2) le (le_min_iff.mp mx).1
  obtain ⟨j⟩ := realize_step (g := g) P v.old ht p a hm n c
  obtain ⟨V,_,root,q₀⟩ := j.roots v.coupling p a hm hh R.fits.1 R.fits.2.1
  exact ⟨three_income j p a R T v.coupling hm hh hl units good i fit h₀ f,
    three_masks j p a R T root q₀ v.coupling hm hh hl units good i f⟩

theorem earn_step (p : 0 < t) (a : t ≤ 1/2) (hm : 0 < m) (hh : 0 < H)
    (hl : 2 ≤ l.val) (w₀ : Allowance) (w : Ledger) (ht : 0 < τ) (n : Coercive l τ m H)
    (v : Admitted l r m s) : ∃ y, Transports l τ g.le w₀ s w y := by
  obtain ⟨P⟩ := allow g p hm hh v
  obtain ⟨_,_,_,a₀⟩ := make_room hm hh P w
  exact pass (g := g) p a a₀ hm hh hl w₀ ht n

end
end YMCS.Torus.Vacuum.Slice.Continuation
