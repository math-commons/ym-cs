import CrossPanelGap

/-!
# A scalar test on two raw partition functions at the same cutoff

Choose a mesh near the smaller cube and replicate the integer side counts.
The reference term cancels before the continuum limit.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid

variable {g R S M : ℝ} {r : ℕ} {k : ℤ} {P : Period → ℝ}

def dilation (r : ℕ) : ℕ+ := ⟨4*(r+1), by omega⟩

def wide (r : ℕ) (o : Mesh S) : Mesh S :=
  ⟨o.a,o.pos,fun i => dilation r * o.sides i,
    fun i => (o.counts i).trans (Nat.le_mul_of_pos_left _ (dilation r).pos),
    o.ref,o.ref_count,o.nearest⟩

lemma wide_length (r : ℕ) (o : Mesh S) (i : Axis) :
    lengths (wide r o) i = 2*width r * lengths o i := by
  change o.a * (↑((4*(r+1))*(o.sides i).val):ℝ) = _ * (o.a * (o.sides i).val)
  unfold width degree
  push_cast
  ring

lemma wide_volume (r : ℕ) (o : Mesh S) :
    volumeRatio (wide r o) = (2*width r)^3 * volumeRatio o := by
  unfold volumeRatio
  simp_rw [wide_length,Finset.prod_mul_distrib,Finset.prod_const]
  rw [Finset.card_univ,Fintype.card_fin]
  change 2^3*(width r)^3 * (∏ i, lengths o i)/(o.a*o.ref.val)^3 = _
  ring

lemma wide_limit (r : ℕ) (R S : ℝ) :
    Tendsto (wide r) (base S (1/2*R)) (base S (width r*R)) := by
  have a : Tendsto thermalNode (base S (1/2*R)) (𝓝 ((0:ℝ),cell (1/2*R) (1/2*R) (1/2*R))) :=
    tendsto_comap
  apply tendsto_comap_iff.mpr
  refine a.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  have v : cell (width r*R) (width r*R) (width r*R) i =
      2*width r * cell (1/2*R) (1/2*R) (1/2*R) i := by
    fin_cases i <;> change width r*R = 2*width r*(1/2*R) <;> ring
  rw [v]
  exact ((tendsto_pi_nhds.mp a.snd_nhds i).const_mul _).congr fun o => (wide_length r o i).symm

def rawDrop (g : ℝ) (k : ℤ) (r : ℕ) (o : Mesh S) :=
  (width r)^2 * (8 * physicalLog g k o - physicalLog g k (wide r o)/(width r)^3)

theorem raw_cancel (p : 0 < g) (k : ℤ) (r : ℕ) (o : Mesh S) :
    rawDrop g k r o =
      (width r)^2 * (8 * readLog g k o - readLog g k (wide r o)/(width r)^3) := by
  simp only [rawDrop,readLog,subtract_log (positive_trace k) p,Complex.ofReal_re,Real.log_exp,
    wide_volume]
  have h : referenceLog g k (wide r o) = referenceLog g k o := rfl
  rw [h]
  have u := one_pos.trans_le (width_ge r)
  field_simp
  ring

lemma drop_formula (F : Box) (r : ℕ) :
    cubeDrop F r = (width r)^2 * (8*F (1/2) (1/2) (1/2) - F (width r) (width r) (width r)/(width r)^3) := by
  unfold cubeDrop LimitRank.dens
  ring

theorem raw_drop_limit (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S) (r : ℕ) :
    Tendsto (rawDrop g k r) (base S (1/2*R)) (𝓝 (cubeDrop (box P R) r)) := by
  have d : 0 < 1/2*R := by positivity
  have v := mul_pos (one_pos.trans_le (width_ge r)) c
  have h := mesh_log p a b (cell_live d d d) (show Tendsto id (base S (1/2*R)) (base S (1/2*R)) from tendsto_id)
  have u := mesh_log p a b (cell_live v v v) (wide_limit r R S)
  have f := ((h.const_mul 8).sub (u.div_const ((width r)^3))).const_mul ((width r)^2)
  have e : cubeDrop (box (relative P S) R) r = cubeDrop (box P R) r := by
    rw [relative,shift_box,drop_shift]
  rw [← e,drop_formula]
  exact f.congr fun o => (raw_cancel p k r o).symm

def ScalarTest (g : ℝ) (k : ℤ) (S R : ℝ) (r : ℕ) (M : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ o in base S (1/2*R), rawDrop g k r o ≤ M - overhead r - ε

theorem scalar_iff (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S) :
    ScalarTest g k S R r M ↔ cubeDrop (box P R) r + overhead r < M := by
  have u := raw_drop_limit p a c b r
  haveI := base_live b (show 0 < 1/2*R by positivity)
  constructor
  · rintro ⟨ε,h,v⟩
    linarith [le_of_tendsto_of_frequently u v]
  intro d
  let ε := (M - overhead r - cubeDrop (box P R) r)/2
  have j : cubeDrop (box P R) r < M - overhead r - ε := by unfold ε; linarith
  exact ⟨ε,by unfold ε; linarith, (u.eventually (gt_mem_nhds j)).frequently.mono
    fun _ h => le_of_lt h⟩

theorem regulator_gap (k : ℤ) (p : 0 < g) :
    ∃ (P : Period → ℝ) (α : ℕ → ℝ), Candidate g k P ∧ TrueLimit g k P ∧
      (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧ Profile α (truePrice α g k) g k P ∧
      ∀ {S R : ℝ} {r : ℕ} {M : ℝ} {U : Set (ℝ × ℝ)}, 0 < S → 0 < R → 0 < r → denseShapes U r →
      PanelTests α (truePrice α g k) g k R r M U → ScalarTest g k S R r M →
      ∀ z : ℝ, Result (box (slide P z) R) r ∧
        ∃ μ, 0 < μ ∧ Strip.Reconstructs (box (slide P z) R) μ := by
  obtain ⟨P,α,a,v,o,e,h,_,t⟩ := calibrated_gap k p
  exact ⟨P,α,a,v,o,e,h,fun b c j d q f => t c j d q ((scalar_iff p a c b).mp f)⟩

end YMCS.Five.Exterior.Slab
