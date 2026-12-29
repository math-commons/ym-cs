import MixedMatch
import RestrictDisk
import ThreeLogDisk
import WindowTransport
/-!
# Uniform analytic parameters ahead of the level choice
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison
noncomputable section
variable {l : ℕ+} {M : Shape} {r m H d δ t : ℝ} {s : Layer t}
  {P : MatrixAllowance l r m H s} {w : Ledger} {S : Scale l m H}

def Ledger.times (w : Ledger) (k : ℕ) : Ledger :=
  ⟨w.ρ,w.pos,w.r,w.rate,w.K*k,mul_nonneg w.nn (by positivity)⟩

theorem level_origin : ∃ w : Ledger, ∀ (k : ℕ) (M : Shape) (β : ℝ),
    HasLog (w.times k) (fun U => β * Torus.energy U) (Laws.start M β k) := by
  obtain ⟨r,K,σ,p,_,a⟩ := WilsonFree.choose_disk (one_pos : (0:ℝ) < 1)
  obtain ⟨b,hb,T,recipe⟩ := ScoreRows.recipe p
  let J := 16 * WilsonFree.size r K σ
  have pos := WilsonFree.size_nn a
  have nn : 0 ≤ J := by unfold J; positivity
  refine ⟨⟨b,hb,r,a.data.pos,J,nn⟩,fun k N β => ?_⟩
  have v := start_three N k β a recipe
  have eq : levelCost r K σ (k:ℤ) + levelCost r K σ (-(k:ℤ)) = J*k := by
    simp only [levelCost,Int.natAbs_neg,Int.natAbs_natCast,J]
    ring
  rw [eq] at v
  exact v

lemma Room.times (R : Room P w S d δ) (k : ℕ) : Room P (w.times k) S d δ :=
  ⟨R.fits,R.transfer,R.jac,R.rate⟩

lemma Room.narrow (R : Room P w S d δ) {y : ℝ} (py : 0 < y) (e : y ≤ d) :
    Room P w S y δ := by
  obtain ⟨_,h,z,v,c,b,a⟩ := R.fits
  exact ⟨⟨py,e.trans h,z,v,c,e.trans b,a⟩,R.transfer,R.jac,R.rate⟩

lemma Room.shorten (R : Room P w S d δ) (pt : 0 < t) {b : ℝ} (pb : 0 < b) :
    ∃ y : ℝ, Room P w S y δ ∧ halfWidth s*y < b := by
  have h := width_pos s pt
  let y := min d (b/2 / halfWidth s)
  have v : 0 < y := lt_min R.fits.1 (by positivity)
  have k : y*halfWidth s ≤ b/2 := (le_div_iff₀ h).mp (min_le_right _ _)
  exact ⟨y,R.narrow v (min_le_left _ _),(mul_comm _ _).trans_lt (k.trans_lt (half_lt_self pb))⟩

lemma Room.affine (R : Room P w S d δ) (pt : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    FitsIn ((R.next pt).times k) ((R.times k).next pt) := by
  have b := P.lp
  have c := P.ratio_pos
  have u := sub_pos.mpr P.ratio_lt
  have h : 0 ≤ logAllowance l P.α P.L P.ratio + 1 := by
    unfold logAllowance diskCost
    positivity
  have p : (1:ℝ) ≤ k := by exact_mod_cast hk
  have a := le_mul_of_one_le_right h p
  refine ⟨le_rfl,le_rfl,?_⟩
  simp only [Ledger.times,Room.next,transferFee]
  linarith only [a]

lemma HasLog.on_disk {A Q : Field M → ℝ} {I : Laws M} (f : HasLog w A I)
    (e : ∀ v : AngleSlot M → ℝ, Propagation.Box v →
      Q (lift (atField w.ρ v)) = A (lift (atField w.ρ v))) :
    HasLog w Q I := by
  intro i
  obtain ⟨c,G,a,b,h⟩ := f i
  refine ⟨c,G,a,b,fun v hv => ?_⟩
  rw [e v hv]
  exact h v hv

#print axioms level_origin
#print axioms Room.shorten
#print axioms Room.affine
#print axioms HasLog.on_disk
end
end YMCS.Torus.Vacuum.Slice.Continuation
