import FixedBackground

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)

structure Scale (l : ℕ+) (m H : ℝ) where
  α : ℝ
  decay : Decay m H α
  r : ℝ
  K : ℝ
  ρ : ℝ
  σ : ℝ
  η : ℝ
  disk : Disk r K ρ
  recipe : Recipe ρ σ
  window : ChartSize σ η
  rate : r ≤ α * (1/l.val)
  outer : l.val * ρ ≤ 1/6656

variable {m H : ℝ}

theorem choose_scale (l : ℕ+) (p : 0 < m) (k : 0 < H) : Nonempty (Scale l m H) := by
  obtain ⟨α,d⟩ := decay_exists p k
  have ha := d.e
  have e : (0:ℝ) < l.val := by positivity
  obtain ⟨r,K,ρ,t,s,b⟩ := choose_disk (by positivity : 0 < (1/6656:ℝ) / l.val)
  obtain ⟨σ,y,q⟩ := recipe_exists t
  obtain ⟨u⟩ := q _ y le_rfl
  obtain ⟨η,v⟩ := chart_size y
  exact ⟨⟨α,d,min r (α*(1/l.val)),K,ρ,σ,η,smaller b
    (lt_min b.data.pos (by positivity)) (min_le_left _ _),u,v,min_le_right _ _,
    (mul_comm _ _).le.trans ((le_div_iff₀ e).mp s)⟩⟩

namespace Scale

variable (s : Scale l m H)

def limit := (2 * gain l m H s.α)⁻¹
def radius := s.σ * s.limit

lemma scale_pos : 0 < s.limit :=
  inv_pos.mpr (mul_pos (by norm_num) (gain_pos s.decay _))

lemma radius_pos : 0 < s.radius := mul_pos s.window.hp s.scale_pos

lemma scaled {z : ℝ} (e : z ≤ s.limit) : gain l m H s.α * z ≤ 1/2 := by
  have a := gain_pos s.decay l
  exact (mul_le_mul_of_nonneg_left e a.le).trans_eq (by rw [limit]; field_simp)

lemma high_bound (b : Controls m H W) (a : Reach (anchor l M) W.op 26)
    {z : ℝ} (p : 0 ≤ z) (e : z ≤ s.limit) :
    Fits (markAt l M) s.disk.data.pos.le (highInput W z) (1/2) :=
  (high_fits W s.decay b a s.disk.data.pos.le p s.rate).expand (s.scaled e)

lemma reads_high (b : Controls m H W) (a : Reach (anchor l M) W.op 26)
    {z : ℝ} (p : 0 ≤ z) (e : z ≤ s.limit) (u : Slot l M → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    WilsonFree.Reads (highInput W z) (unitPoint u hu) (fill (offset W z (wave u))) :=
  high_reads W s.decay b a s.disk.data.pos.le p s.rate ((s.scaled e).trans (by norm_num)) u hu

end Scale


end
end YMCS.Torus.Vacuum.Slice
