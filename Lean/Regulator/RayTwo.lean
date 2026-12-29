import RayOne
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

/-- Just the unmarked part of FixedTorusLimit, for every physical
reference and positive coupling. -/
def PartitionLimit (k : ℤ) :=
  ∀ {R g : ℝ}, 0 < R → 0 < g →
    ∃ F, Returns (thermalNode (R := R)) (partition g k) sizes F ∧
      ∀ L ∈ sizes, (F L).im = 0 ∧ 0 < (F L).re

theorem two_blocks {m : ℕ+} (hl : 1 < l.val) (hm : 1 < m.val)
    (cop : Nat.Coprime l.val m.val) (a : OneBlock l k) (b : OneBlock m k) :
    PartitionLimit k := by
  intro R g hR hg
  have p := log_pos (show 1 < (l.val:ℝ) by exact_mod_cast hl)
  have q := log_pos (show 1 < (m.val:ℝ) by exact_mod_cast hm)
  have ind := coprime_logs hl hm cop
  have each (L) : ∃ z : ℝ, L ∈ sizes → 0 < z ∧
      Tendsto (partition g k) (approach (thermalNode (R := R)) L) (𝓝 (z:ℂ)) := by
    by_cases hL : L ∈ sizes
    · have av := thermal_available hR L hL
      choose z hz using a hR hg L hL
      choose w hw using b hR hg L hL
      exact ⟨z 0,fun _ => ⟨(hz 0).1,pure_limits _ (fun r => r.pos) av p q ind
        (F := fun s => z s) (G := fun s => w s) (fun s => (hz s).2) (fun s => (hw s).2)⟩⟩
    exact ⟨1,fun hs => False.elim (hL hs)⟩
  choose z hz using each
  have joint : ∀ L ∈ sizes, (approach (thermalNode (R := R)) L).NeBot ∧
      Tendsto (partition g k) (approach (thermalNode (R := R)) L) (𝓝 (z L:ℂ)) :=
    fun L hL => ⟨thermal_samples hR L hL,(hz L hL).2⟩
  exact ⟨fun L => (z L:ℂ),⟨continuous_returns _ _ _ _ joint,joint⟩,
    fun L hL => ⟨Complex.ofReal_im _,(hz L hL).1⟩⟩

end
end YMCS.Torus.ObservationGrid
