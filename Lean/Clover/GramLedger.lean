import GramModulus
import MixedReserve
/-!
# A real logarithm with a per-site bound for arbitrary overlapping frames
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison YMCS.SeriesGradient
noncomputable section
variable {l : ℕ+} {M : Shape} {r ρ t J m H d δ τ β K : ℝ}
  {G : Dens M} {w : Ledger} {A Q : Field M → ℝ} {I : Laws M} {k : ℕ}


def LocalVariation (ρ b : ℝ) (G : Dens M) :=
  ∀ (v u : AngleSlot M → ℝ), Propagation.Box v → Propagation.Box u →
    ∀ g : Frames M, lift (atField ρ v) = rotate g (lift (atField ρ u)) →
    ∀ i, (evaluateReal (G i) u).re ≤ (evaluateReal (G i) v).re + b

def RealIncome (A : Field M → ℝ) (I : Laws M) (ρ c : ℝ) (G : Dens M) :=
  ∀ v : AngleSlot M → ℝ, Propagation.Box v →
    ‖I.a (lift (atField ρ v))‖ =
      Real.exp (c + (YMCS.SeriesGradient.total G v).re - A (lift (atField ρ v)))

def Modulus (w : Ledger) (b : ℝ) (A : Field M → ℝ) (I : Laws M) :=
  ∃ (c : ℝ) (G : Dens M), pays w.rate.le w.K G ∧
    LocalVariation w.ρ b G ∧ RealIncome A I w.ρ c G

structure JointLog (w : Ledger) (b : ℝ) (A : Field M → ℝ) (I : Laws M) : Prop where
  signed : HasLog w A I
  real : Modulus w b A I

variable {b b' : ℝ}

theorem Modulus.restrict {z : Ledger} (data : Modulus w b A I)
    (e : FitsIn z w) (le : b ≤ b') : Modulus z b' A I := by
  have p := div_pos z.pos w.pos
  have q := (div_le_one w.pos).mpr e.1
  obtain ⟨c,G,a,h,j⟩ := data
  refine ⟨c,restrictLog (z.ρ/w.ρ) G,?_,?_,?_⟩
  · exact fun x => (radial_price _ _ p q).trans
      ((lower_price _ _ _ e.2.1 _ _).trans ((a x).trans e.2.2))
  · intro v u hv hu g x i
    have eq := h _ _ (scale_box v hv p q) (scale_box u hu p q) g
    rw [raw_radial _ w.pos,raw_radial _ w.pos] at eq
    rw [restrictLog,read_radial p q _ hu,read_radial p q _ hv]
    exact (eq x i).trans (add_le_add_right le _)
  intro u hu
  have x := j _ (scale_box u hu p q)
  rw [raw_radial _ w.pos] at x
  simp only [YMCS.SeriesGradient.total,restrictLog,read_radial p q _ hu]
  exact x

theorem JointLog.restrict {z : Ledger} (data : JointLog w b A I)
    (e : FitsIn z w) (le : b ≤ b') : JointLog z b' A I :=
  ⟨data.signed.restrict e,data.real.restrict e le⟩

theorem JointLog.on_disk (f : JointLog w b A I)
    (e : ∀ v : AngleSlot M → ℝ, Propagation.Box v →
      Q (lift (atField w.ρ v)) = A (lift (atField w.ρ v))) :
    JointLog w b Q I := by
  obtain ⟨c,G,p,a,n⟩ := f.real
  exact ⟨f.signed.on_disk e,c,G,p,a,fun v hv => by rw [e v hv]; exact n v hv⟩

def Ledger.meet (x y : Ledger) : Ledger :=
  ⟨min x.ρ y.ρ,lt_min x.pos y.pos,min x.r y.r,lt_min x.rate y.rate,
    max x.K y.K,le_max_of_le_left x.nn⟩

lemma Ledger.common (x y : Ledger) (k : ℕ) :
    FitsIn ((x.meet y).times k) (x.times k) ∧ FitsIn ((x.meet y).times k) (y.times k) := by
  have a : (0:ℝ) ≤ k := Nat.cast_nonneg _
  exact ⟨⟨min_le_left _ _,min_le_left _ _,mul_le_mul_of_nonneg_right (le_max_left _ _) a⟩,
    ⟨min_le_right _ _,min_le_right _ _,mul_le_mul_of_nonneg_right (le_max_right _ _) a⟩⟩

#print axioms Modulus.restrict
#print axioms JointLog.on_disk

end
end YMCS.Torus.Vacuum.Slice.Continuation
