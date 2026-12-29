import LoopTimeEvery
/-!
# Diagonal selection of an increasing family of finite Wilson tests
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

open Transfer CommonTime
namespace Grid
variable {G : Grid ℕ} {l : ℕ} {z : ℕ → ℤ} {μ : ℝ} {S : Data}

def tests (n : ℕ) : Finset TestWord :=
  (range n).image (Classical.choose (exists_surjective_nat TestWord))

lemma tests_exhaust (v : TestWord) : ∀ᶠ n in atTop, v ∈ tests n := by
  obtain ⟨k,e⟩ := Classical.choose_spec (exists_surjective_nat TestWord) v
  filter_upwards [eventually_gt_atTop k] with n h
  exact mem_image.mpr ⟨k,mem_range.mpr h,e⟩

lemma choose_rows (d : G.Grows atTop) (l : ℕ) {P : ℕ → ℕ → Prop}
    (h : ∀ n, ∃ᶠ j in atTop, P n j) :
    ∃ (φ r : ℕ → ℕ) (S : Data) (Q : ProbabilityMeasure TraceBox),
      Converges G.beta l G.loops φ Q ∧ StrictMono r ∧
      (G.along φ).HasLimit atTop l S ∧ ∀ n, P (r n) (φ n) := by
  choose j a b using fun n => frequently_atTop.mp (h n) n
  obtain ⟨ψ,e,u⟩ := strictMono_subseq_of_id_le a
  obtain ⟨χ,S,Q,⟨k,w⟩,c⟩ := compact (d.along u.tendsto_atTop) l
  exact ⟨(j ∘ ψ) ∘ χ,ψ ∘ χ,S,Q,⟨u.comp k,w⟩,e.comp k,c,fun n => b _⟩

def Live (G : Grid ℕ) (l : ℕ) (z : ℕ → ℤ) :=
  ∃ (F : Finset TestWord) (c : ℝ), 0 < c ∧
    ∀ᶠ j in atTop, ∃ v ∈ F, c ≤ G.bent l z v 2 j

theorem every_signal (d : G.Grows atTop) (h : G.At atTop z 1) :
    G.Every l Signal ↔ G.Live l z := by
  constructor
  · intro g
    by_contra! b
    unfold Live at b
    push Not at b
    have u (n : ℕ) : ∃ᶠ j in atTop, ∀ v ∈ tests n,
        G.bent l z v 2 j < 1 / ((n:ℝ)+1) :=
      b (tests n) (1 / ((n:ℝ)+1)) (by positivity)
    obtain ⟨φ,r,S,_,⟨a,_⟩,y,k,e⟩ := choose_rows d l u
    obtain ⟨v,p⟩ := g φ a S k
    have t := k.bent (h.along a.tendsto_atTop) v 2
    have q := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp y.tendsto_atTop
    apply p.not_ge
    refine le_of_tendsto_of_tendsto t q ?_
    filter_upwards [y.tendsto_atTop.eventually (tests_exhaust v)] with n s
    exact (e n v s).le
  rintro ⟨F,c,p,e⟩ φ a S k
  obtain ⟨v,_,b⟩ := (frequently_exists_finset F).mp
    (a.tendsto_atTop.eventually e).frequently
  exact (k.signal (h.along a.tendsto_atTop)).mp ⟨v,c,p,b⟩

end Grid

#print axioms Grid.tests_exhaust
#print axioms Grid.choose_rows
#print axioms Grid.every_signal

end YMCS.Torus.WilsonLoop.Time
