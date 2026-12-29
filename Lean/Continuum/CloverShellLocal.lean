import CloverShellSite
/-! For both the Wilson and paired measures the expected scaled plaquette sum is bounded by a fixed constant plus a single finite-volume correction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}

lemma stationary_gauge (N : Shape) (β : ℝ) : Stationary (Torus.gauge (N:=N) β) := by
  intro v U
  have h : energy (slide v U) = energy U := by
    refine Fintype.sum_equiv (addr v) _ _ fun x => ?_
    simp only [face_slide]
  simp only [Torus.gauge,h]

lemma stationary_pair (N : Shape) (β : ℝ) (k : ℤ) :
    Stationary (paired (N:=N) β k) := by
  intro v U
  rw [paired,paired,stationary_gauge N β v U,slide_det]

def perSite (N : Shape) (β z : ℝ) := z + 9 * Real.log β / Forest.count N

lemma per_site (b : Continuous w) (h : Stationary w) (q : controlled β z w) (x : Site N) :
    β * avg w (localHeat x) ≤ perSite N β z := by
  rw [controlled,extensive b h x] at q
  rw [perSite,← sub_le_iff_le_add',le_div_iff₀ (count_pos _)]
  linarith

def PairHeat (N : Shape) (β : ℝ) (k : ℤ) (B : ℝ) :=
  ∀ x : Site N, β * avg (Torus.gauge β) (localHeat x) ≤ B ∧
    β * avg (paired β k) (localHeat x) ≤ B

theorem local_moments (k : ℤ) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Forest.Wide N →
      PairHeat N β k (perSite N β z) := by
  obtain ⟨z,u,t⟩ := bare_moments k
  refine ⟨z,u,?_⟩
  filter_upwards [t] with β q N h x
  exact ⟨per_site (gauge_continuous _) (stationary_gauge _ _) (q N h).1 x,
    per_site (paired_cont _ _) (stationary_pair _ _ _) (q N h).2 x⟩

end YMCS.Marked.Shell
end
