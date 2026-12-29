import LevelSeries
import TraceEvaluation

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

def lattice (ρ : ℝ) (T : Input N J) : Coeff N J :=
  embed _ (dirac (1 : Field N)) + perturb ρ T

def initial (r ρ : ℝ) := 192 * Real.exp r * ρ

lemma initial_pos (hp : 0 ≤ ρ) (r : ℝ) : 0 ≤ initial r ρ := by unfold initial; positivity

lemma inverse_step {A B E : Coeff N J} (a : B*A = 1)
    (k : Rows (actual site p hr) B K)
    {z : ℝ} (hz : 0 ≤ z) (hK : 0 ≤ K)
    (e : Rows (actual site p hr) E z) (sm : K*z ≤ 1/4) :
    ∃ R, R * (A+E) = 1 ∧ (A+E) * R = 1 ∧ Rows (actual site p hr) R (2*K) := by
  obtain ⟨V,hV,_,bound⟩ := TraceSeries.resolvent_rows (KernelInverse.negate (product k e hz))
    (mul_nonneg hK hz) sm
  have eq : (V * B) * (A+E) = 1 := by
    rw [mul_assoc,mul_add,a,← sub_neg_eq_add,hV]
  exact ⟨_,eq,_root_.mul_eq_one_comm.mp eq,product bound k hK⟩

structure Disk (r K ρ : ℝ) : Prop where
  data : Warrant r K
  hp : 0 ≤ ρ
  hs : ρ ≤ 1/4
  tiny : K * initial r ρ ≤ 1/16

lemma disk_size (d : Warrant r K) : ∃ δ, 0 < δ ∧ ∀ ρ, 0 ≤ ρ → ρ ≤ δ → Disk r K ρ := by
  let C := K*(192 * Real.exp r)
  have h : 0 < C := mul_pos d.bound (by positivity)
  refine ⟨min (1/4) (1/16/C),by positivity,fun ρ a b =>
    ⟨d,a,b.trans (min_le_left _ _),?_⟩⟩
  have k := (le_div_iff₀ h).mp (b.trans (min_le_right _ _))
  rw [mul_comm] at k
  exact (mul_assoc _ _ _).symm.le.trans k

structure Base (p : J → Point N 1) (r K ρ : ℝ) (T : Input N J) (V : Coeff N J) : Prop where
  disk : Disk r K ρ
  fits : Fits p disk.data.pos.le T 1
  left : V * lattice ρ T = 1
  right : lattice ρ T * V = 1
  rows : Rows (actual site p disk.data.pos.le) V (2*K)

theorem base_exists (d : Disk r K ρ) {T : Input N J} (ht : Fits p d.data.pos.le T 1) :
    ∃ V, Base p r K ρ T V := by
  obtain ⟨B,a,_,k⟩ := d.data.available N p
  have t := perturb_row p d.data.pos.le d.hp d.hs ht
  obtain ⟨V,u,v,w⟩ := inverse_step a k (initial_pos d.hp r) d.data.bound.le t
    (d.tiny.trans (by norm_num))
  exact ⟨V,d,ht,u,v,w⟩

theorem lattice_read (d : Disk r K ρ) {T : Input N J} (ht : Fits p d.data.pos.le T 1)
    {v : Value (J →₀ ℕ)} {u : Vacuum.Space N} (hu : Reads T v u) :
    ev v (lattice ρ T) = dirac (chart ρ u) := by
  change (evaluate v).mapMatrix (lattice ρ T) = _
  rw [lattice,map_add]
  exact (congrArg₂ (· + ·) (ev_embed v _) (perturb_read p d.data.pos.le d.hp d.hs ht hu)).trans
    (add_sub_cancel _ _)


end
end YMCS.Torus.WilsonFree
