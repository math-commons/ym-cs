import ProjectedSum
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

variable (hu : Box u) (hx : Box x) (y : Slot l M → ℝ) (w₀ : AngleSlot M → ℝ)
  (rd : ∀ i, evaluate (unitPoint _ (both u x hu hx)) (unpack X T N i) = (argument w₀ y i:ℂ))

include rd in
lemma read_compact (i : Letter l M) :
    evaluate (unitPoint _ (both u x hu hx)) (trialRows X T N i) =
      (((1/4:ℝ) • argument w₀ y) i:ℂ) := by
  have b : trialRows X T N = (1/4:ℝ) • unpack X T N := by
    rw [unpack,smul_smul,show (1/4:ℝ)*4 = 1 by norm_num,one_smul]
  rw [b,Pi.smul_apply,map_smul,rd,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.real_smul]

include xf tf nf dr rd
lemma read_small : Box y := by
  intro i
  have e : ‖evaluate (unitPoint _ (both u x hu hx)) (active X T N i)‖ ≤ 5/8 :=
    (contract _ _).trans (row_norm _ _ _ _ (active_price hr T X hs dr N xf tf nf) i)
  rw [active,rd,argument,Sum.elim_inl,Complex.norm_real,Real.norm_eq_abs] at e
  exact e.trans (by norm_num)

def fullRow := ∑ j, energyRow P U T X N j

theorem read_energy (hw : Box w₀) :
    evaluateReal (fullRow P U T X N) (Sum.elim x u) =
      combinedAt P U w₀ y - SeriesGradient.total P.low w₀ := by
  have h := read_small hr u x T X hs dr N xf tf nf hu hx y w₀ rd
  have b := box_arg w₀ y hw h
  have v := both u x hu hx
  have z := apply_rows (row_norm _ _ _ _ (unpack_price hr T X hs dr N xf tf nf)) v b rd
  have k := apply_rows
    (fun i => (row_norm _ _ _ _ (compact_price hr T X hs dr N xf tf nf) i).trans
      (by norm_num : (1:ℝ)/4 ≤ 1)) v
    (Degrees.inside _ b (x := 1/4) (by norm_num)) (read_compact u x T X N hu hx y w₀ rd)
  have e := apply_rows
    (fun i => (row_norm _ _ _ _ (active_price hr T X hs dr N xf tf nf) i).trans
      (by norm_num : (5:ℝ)/8 ≤ 1)) v h (fun i => rd (Sum.inl i))
  have a : evaluateReal (fullRow P U T X N) (Sum.elim x u) =
      ∑ i, evaluateReal (energyRow P U T X N i) (Sum.elim x u) := by
    simp only [fullRow,eval_eq _ _ v,map_sum]
  rw [a]
  simp only [energyRow,sum_read v,e,z,k,sum_add_distrib,combinedAt,lowAt,SeriesGradient.total]
  abel
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
