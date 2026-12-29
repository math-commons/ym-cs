import CloverResponseApart
/-! Uniform fractional separation across all pairs near one continuum sample. Arbitrary choices of integer lifts are allowed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def Spacing (X : Samples n) (δ : ℝ) :=
  ∀ i j : Fin n, i ≠ j → ∃ d : Axis, ∀ m : ℤ, 16*δ < |X.2 j d - X.2 i d - m|

lemma positive_spacing (h : X ∈ separated n) : ∃ δ : ℝ, 0 < δ ∧ Spacing X δ := by
  have a (i j : Fin n) :
      ∀ᶠ δ in 𝓝[>] (0:ℝ), i ≠ j → ∃ d : Axis, ∀ m : ℤ, 16*δ < |X.2 j d - X.2 i d - m| := by
    by_cases b : i = j
    · exact .of_forall fun _ t => (t b).elim
    obtain ⟨d,c⟩ := h.2 j i (Ne.symm b)
    let x := X.2 j d - X.2 i d
    have g : x ∈ (Set.range ((↑) : ℤ → ℝ))ᶜ := fun ⟨m,e⟩ => c m e.symm
    obtain ⟨ε,p,r⟩ := Metric.isOpen_iff.mp Real.isClosed_range_intCast.isOpen_compl x g
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show 0 < ε/16 by positivity))] with δ q _
    refine ⟨d,fun m => ?_⟩
    have f : ε ≤ dist (m:ℝ) x :=
      le_of_not_gt fun e => r (Metric.mem_ball.mpr e) ⟨m,rfl⟩
    rw [Real.dist_eq,abs_sub_comm] at f
    change δ < ε/16 at q
    exact lt_of_lt_of_le (by linarith only [q] : 16*δ < ε) f
  have g : ∀ᶠ δ in 𝓝[>] (0:ℝ), Spacing X δ :=
    eventually_all.mpr fun i => eventually_all.mpr (a i)
  exact (eventually_mem_nhdsWithin.and g).exists

lemma spaced_far (q : Spacing X δ) (p : 0 < δ) :
    ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ i j : Fin n, i ≠ j → ¬ Near (8*δ) (o.node i) (o.node j) := by
  have t : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) :=
    tendsto_comap
  have v (i : Fin n) (d : Axis) :
      Tendsto (fun o : Observation 1 n => (sample o).2 i d) (approach fieldNode X)
        (𝓝 (X.2 i d)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t.snd_nhds.snd_nhds i) d
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : i = j
  · exact .of_forall fun _ a => (a e).elim
  obtain ⟨d,b⟩ := q i j e
  filter_upwards [Metric.tendsto_nhds.mp ((v j d).sub (v i d)) _ p] with o h _ y
  obtain ⟨m,a⟩ := y d
  have g := b (m + o.turns j d - o.turns i d)
  rw [Real.dist_eq] at h
  simp only [sample] at h
  simp only [posn] at a
  push_cast at g
  rcases lt_abs.mp g with g|g <;> linarith only [g,p,abs_lt.mp h,abs_le.mp a]

end YMCS.Marked.Replicas
end
