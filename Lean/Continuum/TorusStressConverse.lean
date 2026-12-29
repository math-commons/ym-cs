import TorusStressTailOne
/-! The uniform one-state tail, even on one bounded aspect range, forces the earlier scalar rank-one result. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {s K B : ℝ} {S : Spectrum (rect P)} {r : ℕ}

def OneRange (k : ℤ) : Prop :=
  ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧ ∃ᶠ B : ℝ in atTop,
    Near (squareRegion B 6) (LongTail k 1 B μ C)

lemma single_range (a : LargeVolumes k 1) : OneRange k := by
  obtain ⟨d,μ,C,p,h,m,c,u⟩ := a
  have e : d = 1 := by omega
  subst d
  exact ⟨μ,C,m,c,(u 6 (by norm_num)).frequently⟩

lemma range_price (a : OneRange k) (f : Replicas.Profile k P) (h : Regular P) :
    ∃ s : ℝ, 0 < s ∧ cubeCost (Five.box P s) ≤ 1/1600 := by
  obtain ⟨S⟩ := spectra h.trace
  obtain ⟨μ,C,p,_,u⟩ := a
  obtain ⟨B,g,b,m⟩ := (u.and_eventually ((eventually_gt_atTop 0).and
    ((tail_fades p C).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/22400))))).exists
  have y : 0 < 3*B := by positivity
  have v (x : ℝ) (e : x ∈ Set.Icc (3*B) (2*(3*B))) : x ∈ Set.Icc B (6*B) :=
    ⟨by linarith [e.1],by linarith [e.2]⟩
  refine ⟨3*B,y,(drop_box h y (u:=1/11200) ?_).trans (by norm_num)⟩
  intro x i z j
  have r := y.trans_le i.1
  have s := y.trans_le j.1
  have w := tail_return f S g (show (x,z) ∈ squareRegion B 6 from ⟨v x i,v z j⟩)
    y r s (by linarith)
  exact (mass_drop (S.heat _ _ r s) y).trans (by linarith)

theorem rank_of_range (c : Candidate 1 k P) (a : OneRange k) : finiteRank P 1 := by
  obtain ⟨h,f⟩ := relative_data c
  obtain ⟨s,p,b⟩ := range_price a f h
  rw [relative,cube_cancel] at b
  have e := (cube_rank c p b 0).1
  rw [unslide] at e
  exact ⟨s,p,e⟩

end YMCS.Marked.Stress
end
