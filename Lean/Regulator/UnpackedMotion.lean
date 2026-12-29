import PreparedMotion
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


open Conversion
variable (A₀ : Frame.Chart) {κ z s₀ d₀ : ℝ} (ht : 0 < t) (lt : t ≤ ρ)
  (a : 0 < η) (o : Window l r D D₀ R η)
  (j₀ : 0 ≤ J₀) (er : J₀*t ≤ 1)

variable (T : Fields M) (U₀ : Fields (fine l M))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U₀)
  (ds : Disk t J₀)
  (X : Displacement l M) (V : SeriesMat l M)
  (noise : Budget A₀ l r D R E J₀ Λ q t η z)
  (rawBound : Rows loc (rawMark l M) hr (sizeAt l r D R E t) Y)
  (matrix : KernelRows.Rows (geo l M hr) V (rootRate l r Λ q))
  (hs : 0 ≤ s₀) (dr : s₀ ≤ r*(1/l.val))

variable (U₁ : AnalyticHistory.Map (fine l M) M)

variable (N : Changes l M)
  (xf : Rows loc (rawMark l M) hr (1/8) X)
  (tf : Rows (fineMark M) (fineMark M) hr 1 T)
  (nf : Rows (Conversion.expand ∘ marks l M) (mix l M) hs (1/8) N)

def unpack (X : Displacement l M) (T : Fields M) (N : Changes l M) :=
  (4:ℝ) • trialRows X T N

def active (X : Displacement l M) (T : Fields M) (N : Changes l M) (j : Slot l M) :=
  unpack X T N (Sum.inl j)

include xf tf in
lemma pack_small : Rows (marks l M) (rawMark l M) hr (1/8) (packed X T) := by
  have p : |(1:ℝ)/4| = 1/4 := abs_of_pos (by norm_num)
  have q : |(1:ℝ)/2| = 1/2 := abs_of_pos (by norm_num)
  rintro (i|i)
  · simp only [packed,marks,Pi.smul_apply,Sum.elim_inl,scaleCost,p]
    linarith [packed_shift hr tf le_rfl xf i]
  simp only [packed,marks,Pi.smul_apply,Sum.elim_inr,scaleCost,p,q]
  linarith [front_bound hr l tf le_rfl i]

include xf tf nf dr
lemma compact_price :
    Rows (Conversion.expand ∘ marks l M) (mix l M) hs (1/4) (trialRows X T N) := by
  intro j
  have e := move (mix l M) hs (rawMark l M) hr {marks l M j} Conversion.expand
    (packed X T j) Conversion.ext (expanding dr) (outer hs)
  rw [Set.image_singleton] at e
  exact (addCost _ _ _).trans ((add_le_add (e.trans (pack_small hr T X xf tf j))
    (nf j)).trans (by norm_num))

lemma unpack_price :
    Rows (Conversion.expand ∘ marks l M) (mix l M) hs 1 (unpack X T N) := by
  intro j
  rw [unpack,Pi.smul_apply,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul_of_nonneg_left (compact_price hr T X hs dr N xf tf nf j)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by norm_num)

theorem active_price :
    Rows (markAt l M) (mix l M) hs (5/8) (active X T N) := by
  intro i
  have b := move (mix l M) hs (rawMark l M) hr {loc i} Conversion.expand
    (packed X T (Sum.inl i)) Conversion.ext (expanding dr) (outer hs)
  rw [Set.image_singleton] at b
  have q : cost (w (rawMark l M) hr {loc i}) (packed X T (Sum.inl i)) ≤ 1/32 := by
    simp only [packed,Pi.smul_apply,Sum.elim_inl,scaleCost,
      abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    linarith [packed_shift hr tf le_rfl xf i]
  rw [active,unpack,Pi.smul_apply,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul_of_nonneg_left ((addCost _ _ _).trans
    (add_le_add (b.trans q) (nf (Sum.inl i)))) (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
