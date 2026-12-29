import FiveTransfer

/-! One underlying mesh suffices. Replicate its sides by integers before
taking the limit, so all five boxes see precisely the same bare coupling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

variable {g R S t x y : ℝ} {k : ℤ} {P : Period → ℝ}

def factor (t : ℝ) : ℕ+ := if t = 3 then 3 else if t = 2 then 2 else 1
def copies (t x y : ℝ) : Shape := ![factor x,factor y,factor t]

def enlarge : Family (Mesh S) S := fun t x y r =>
  ⟨r.a,r.pos,fun i => copies t x y i * r.sides i,
    fun i => (r.counts i).trans (Nat.le_mul_of_pos_left _ (copies t x y i).pos),
    r.ref,r.ref_count,r.nearest⟩

def lines (t x y : ℝ) := ((factor t).val:ℝ) = t ∧ ((factor x).val:ℝ) = x ∧
    ((factor y).val:ℝ) = y

abbrev base (S R : ℝ) := approach (thermalNode (R := S)) (cell R R R)

theorem base_live (hS : 0 < S) (hR : 0 < R) : (base S R).NeBot :=
  thermal_samples hS _ (cell_live hR hR hR)

lemma scaled_length (t x y : ℝ) (r : Mesh S) (i : Axis) :
    lengths (enlarge t x y r) i = ((copies t x y i).val:ℝ) * lengths r i := by
  change r.a * (↑((copies t x y i).val*(r.sides i).val):ℝ) = _ * (r.a * (r.sides i).val)
  push_cast
  ring

lemma lines.nodes (h : lines t x y) (R : ℝ) (i : Axis) :
    ((copies t x y i).val:ℝ) * cell R R R i = cell (t*R) (x*R) (y*R) i := by
  fin_cases i
  · exact congrArg (· * R) h.2.1
  · exact congrArg (· * R) h.2.2
  exact congrArg (· * R) h.1

lemma lines.follow (h : lines t x y) (S R : ℝ) :
    tracks R (base S R) enlarge t x y := by
  have a : Tendsto thermalNode (base S R) (𝓝 (0,cell R R R)) := tendsto_comap
  apply tendsto_comap_iff.mpr
  refine a.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  rw [← h.nodes R i]
  exact ((tendsto_pi_nhds.mp a.snd_nhds i).const_mul _).congr
    fun r => (scaled_length t x y r i).symm

lemma pt111 : lines 1 1 1 := by norm_num [lines,factor]
lemma pt113 : lines 1 1 3 := by norm_num [lines,factor]
lemma pt133 : lines 1 3 3 := by norm_num [lines,factor]
lemma pt333 : lines 3 3 3 := by norm_num [lines,factor]
lemma pt222 : lines 2 2 2 := by norm_num [lines,factor]

theorem same_cutoff (S R : ℝ) : FiveMeshes R (base S R) enlarge :=
  ⟨pt111.follow S R,pt113.follow S R,pt133.follow S R,pt333.follow S R,pt222.follow S R⟩

def raw (g : ℝ) (k : ℤ) (r : Mesh S) : Box :=
  fun a b c => physicalLog g k (enlarge a b c r)

lemma lines.volume (h : lines t x y) (r : Mesh S) :
    volumeRatio (enlarge t x y r) = t*x*y*volumeRatio r := by
  have s : (∏ i, ((copies t x y i).val:ℝ)) = t*x*y := by
    rw [Fin.prod_univ_three]
    change ((factor x).val:ℝ)*((factor y).val:ℝ)*((factor t).val:ℝ) = _
    rw [h.2.1,h.2.2,h.1]
    ring
  unfold volumeRatio
  simp_rw [scaled_length,Finset.prod_mul_distrib,s]
  change (t*x*y*∏ i, lengths r i)/(r.a*r.ref.val)^3 = _
  ring

lemma lines.read (h : lines t x y) (hg : 0 < g) (k : ℤ) (r : Mesh S) :
    measured g k enlarge r t x y =
      raw g k r t x y - t*x*y*(volumeRatio r * referenceLog g k r) := by
  rw [measured,readLog,subtract_log (positive_trace k) hg,Complex.ofReal_re,Real.log_exp,h.volume]
  change raw g k r t x y - _ * referenceLog g k r = _
  ring

theorem exact_tests (hg : 0 < g) (k : ℤ) (r : Mesh S) :
    delta (measured g k enlarge r) = delta (raw g k r) ∧
    logB (measured g k enlarge r) = logB (raw g k r) := by
  simp only [delta,logB,pt111.read hg k r,pt113.read hg k r,pt133.read hg k r,
    pt333.read hg k r,pt222.read hg k r]
  constructor <;> ring

theorem raw_limits (hg : 0 < g) (w : Candidate g k P) (hS : 0 < S) (hR : 0 < R) :
    (base S R).NeBot ∧
    Tendsto (fun r => delta (raw g k r)) (base S R) (𝓝 (delta (box P R))) ∧
    Tendsto (fun r => exp (logB (raw g k r))) (base S R) (𝓝 (exp (logB (box P R)))) := by
  obtain ⟨a,b⟩ := mesh_tests hg w hS hR (same_cutoff S R)
  exact ⟨base_live hS hR,a.congr fun r => (exact_tests hg k r).1,
    b.congr fun r => congrArg exp (exact_tests hg k r).2⟩

end YMCS.Five
end
