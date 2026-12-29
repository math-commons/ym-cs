import WilsonFrames

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ}
variable {K : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}

variable {J' : Type} {p' : J' → Point N 1} {r' K' ρ' : ℝ}

lemma root_invariant {X : Coeff N J} {Y : Coeff N J'} {q q' : ℝ} {hr' : 0 ≤ r'}
    {v : Value (J →₀ ℕ)} {w' : Value (J' →₀ ℕ)} (x : Site N) (g : Frames N)
    (h : Rows (actual site p hr) X q) (lo : 0 ≤ q) (hi : q ≤ 1/4)
    (k : Rows (actual site p' hr') Y q') (lo' : 0 ≤ q') (hi' : q' ≤ 1/4)
    (e : ev w' Y = framed g (ev v X)) :
    evaluate w' (root Y x) = evaluate v (root X x) := by
  have a := root_sum v x h lo hi
  have b := root_sum w' x k lo' hi'
  simp only [e,← framed_pow,frame_trace] at b
  exact neg_injective (b.unique a)

variable {T S : Input N J} {T' S' : Input N J'} {V : Coeff N J} {V' : Coeff N J'}
  (b : Base p r K ρ T V) (b' : Base p' r' K' ρ' T' V')

include b b'

theorem site_invariant (h : Fits p b.disk.data.pos.le S 1)
    (h' : Fits p' b'.disk.data.pos.le S' 1)
    {v : Value (J →₀ ℕ)} {v' : Value (J' →₀ ℕ)} (hv : RealPoint v) (hv' : RealPoint v')
    {t s t' s' : Vacuum.Space N}
    (ht : Reads T v t) (hs : Reads S v s) (ht' : Reads T' v' t') (hs' : Reads S' v' s')
    (g : Frames N) (c : chart ρ' t' = rotate g (chart ρ t))
    (d : chart ρ' s' = rotate g (chart ρ s)) (k : ℤ) (x : Site N) :
    evaluate v' (localLog k ρ' T' V' S' x) = evaluate v (localLog k ρ T V S x) := by
  have a := at_pair b' h' ht' hs'
  have l := (at_read b' ht').1
  rw [c,d] at a
  rw [c] at l
  have e := frame_compare g (at_pair b h ht hs) a l
  have z := root_invariant x g (rel_rows b h) (size_nn b.disk) (small b.disk)
    (rel_rows b' h') (size_nn b'.disk) (small b'.disk) e
  simp only [localLog,level,map_smul]
  split
  · rw [reflect_eval v' hv',reflect_eval v hv,z]
  · rw [z]


end
end YMCS.Torus.WilsonFree
