import LoopTimeDense
/-!
# One subsequence for every real time, arbitrary representatives and the equal-time law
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

abbrev Data := Tape ℝ → ℂ

structure HasLimit (G : Grid I) (f : Filter I) (l : ℕ) (S : Data) : Prop where
  grows : G.Grows f
  all : ∀ w, Tendsto (G.thermal l w) f (𝓝 (S w))

variable {l : ℕ} {S : Data}

lemma HasLimit.along (a : G.HasLimit f l S) {J : Type} {φ : J → I} {g : Filter J}
    (h : Tendsto φ g f) : (G.along φ).HasLimit g l S :=
  ⟨a.grows.along h,fun w => (a.all w).comp h⟩

lemma HasLimit.sample (a : G.HasLimit f l S) (d : G.Tracks f p w) :
    Tendsto (G.sample l p w) f (𝓝 (S w)) :=
  d.same a.grows l (a.all _)

theorem HasLimit.vary (a : G.HasLimit f l S) (w : Tape ℝ) (r : I → ℝ → ℝ)
    (h : ∀ x ∈ w, Tendsto (fun j => r j x.1) f (𝓝 x.1)) :
    Tendsto (fun j => G.thermal l (retime (r j) w) j) f (𝓝 (S w)) := by
  have v : G.Tracks f (fun j t => G.round j (r j t)) w :=
    fun x b => a.grows.rounded _ (h x b)
  exact (a.sample v).congr fun j => by simp only [thermal,Grid.sample,retime_retime]

theorem full_dates {G : Grid ℕ} (d : G.Grows atTop) (l : ℕ)
    (h : ∀ w : Dates, ∃ z, Tendsto (G.thermal l (rational w)) atTop (𝓝 z)) :
    ∃ S, G.HasLimit atTop l S := by
  obtain ⟨r,hr⟩ := rationals
  let H := G.along (Prod.fst : ℕ × ℕ → ℕ)
  have a : H.Grows atTop := d.along first
  have u (w : Tape ℝ) : ∃ z, Tendsto (G.thermal l w) atTop (𝓝 z) := by
    refine diagonal_limit _ (fun n => G.thermal l (rational (retime (r n) w)))
      (fun n => h _) ?_
    have c : H.Tracks atTop (fun j t => H.round j (r j.2 t)) w :=
      fun x _ => a.rounded _ ((hr x.1).comp second)
    refine (clocks a l (a.tracks w) c).congr (fun j => ?_)
    simp only [thermal,Grid.sample,rational,retime_retime]
    rfl
  choose S y using u
  exact ⟨S,d,y⟩

theorem compact {G : Grid ℕ} (d : G.Grows atTop) (l : ℕ) :
    ∃ (φ : ℕ → ℕ) (S : Data) (P : ProbabilityMeasure TraceBox),
      Converges G.beta l G.loops φ P ∧ (G.along φ).HasLimit atTop l S := by
  obtain ⟨ψ,P,a,u⟩ := compactness l G.loops d.even d.thermal
  obtain ⟨χ,b,h⟩ := countable_subsequence (d.along a.tendsto_atTop) l
  obtain ⟨S,t⟩ := full_dates ((d.along a.tendsto_atTop).along b.tendsto_atTop) l h
  exact ⟨ψ ∘ χ,S,P,⟨a.comp b,fun _ x => (u _ x).comp b.tendsto_atTop⟩,t⟩

end Grid

#print axioms Grid.HasLimit.along
#print axioms Grid.HasLimit.sample
#print axioms Grid.HasLimit.vary
#print axioms Grid.full_dates
#print axioms Grid.compact

end YMCS.Torus.WilsonLoop.Time
