import LoopTimeIndependence
/-!
# Sequential compactness on rational dates and a uniform approximation criterion
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}

abbrev Dates := Tape ℚ

def rational (w : Dates) := retime (fun r : ℚ => (r:ℝ)) w

theorem countable_subsequence {G : Grid ℕ} (d : G.Grows atTop) (l : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ w : Dates, ∃ z,
      Tendsto ((G.along φ).thermal l (rational w)) atTop (𝓝 z) := by
  let u := fun j (w : Dates) => G.thermal l (rational w) j
  have k : IsCompact {g : Dates → ℂ | ∀ w, g w ∈ Metric.closedBall (0:ℂ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have v : ∀ᶠ j in atTop, u j ∈ {g : Dates → ℂ | ∀ w, g w ∈ Metric.closedBall (0:ℂ) 1} := by
    filter_upwards [thermal_le d l] with j a q
    rw [Metric.mem_closedBall,dist_zero_right]
    exact a _
  obtain ⟨g,_,φ,h,s⟩ := k.tendsto_subseq' v.frequently
  exact ⟨φ,h,fun y => ⟨g y,tendsto_pi_nhds.mp s y⟩⟩

lemma first : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨(n,0),fun _ h => h.1⟩

lemma second : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨(0,n),fun _ h => h.2⟩

lemma diagonal_limit (x : ℕ → ℂ) (a : ℕ → ℕ → ℂ)
    (c : ∀ n, ∃ z, Tendsto (a n) atTop (𝓝 z))
    (d : Tendsto (fun p : ℕ × ℕ => a p.2 p.1 - x p.1) atTop (𝓝 0)) :
    ∃ z, Tendsto x atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε h
  have b := (by positivity : 0 < ε/3)
  obtain ⟨⟨m,n⟩,s⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp d _ b)
  have u (i : ℕ) (r : m ≤ i) : dist (a n i) (x i) < ε/3 := by
    rw [dist_eq_norm]
    simpa only [dist_zero_right] using s (i,n) ⟨r,le_rfl⟩
  obtain ⟨_,t⟩ := c n
  obtain ⟨k,r⟩ := Metric.cauchySeq_iff.mp t.cauchySeq _ b
  refine ⟨max m k,fun i e j g => ?_⟩
  have p := r i ((le_max_right _ _).trans e) j ((le_max_right _ _).trans g)
  have v := u i ((le_max_left _ _).trans e)
  have q := u j ((le_max_left _ _).trans g)
  rw [dist_comm] at v
  linarith only [p,v,q,dist_triangle (x i) (a n i) (x j),dist_triangle (a n i) (a n j) (x j)]

lemma rationals : ∃ r : ℕ → ℝ → ℚ, ∀ x : ℝ, Tendsto (fun j => (r j x:ℝ)) atTop (𝓝 x) := by
  have k (j : ℕ) (x : ℝ) : ∃ y : ℚ, x < (y:ℝ) ∧ (y:ℝ) < x + 1 / ((j:ℝ)+1) :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose r u v using k
  refine ⟨r,fun x => ?_⟩
  have h : Tendsto (fun j : ℕ => x + 1 / ((j:ℝ)+1)) atTop (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=x)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => (u j x).le) (fun j => (v j x).le)

end Grid

#print axioms Grid.countable_subsequence
#print axioms Grid.first
#print axioms Grid.second
#print axioms Grid.diagonal_limit
#print axioms Grid.rationals

end YMCS.Torus.WilsonLoop.Time
