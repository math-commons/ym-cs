import WModeLimits
/-! Large contrasts on arbitrarily fine meshes force a fixed mode in every such limit. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {θ : ℝ} {R : Responses}
    (A : TorusLimit M b k L θ R) {p : ℕ} {x : ℕ → ℤ} {t : ℝ}

variable {F : C(Area,ℂ)} {c d ε δ : ℝ} {S : Finset Index}

def Evidence (M : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p : ℕ) (F : C(Area,ℂ)) (c d ε : ℝ) (i : ℕ) :=
  ∃ u : ℤ, (u:ℝ)/span M i ∈ Set.Icc c d ∧ ε ≤ jump (M i) (b i) k (L i p) u F

include A

lemma one_mode (h : Detector F θ c ε S δ) (w : d ≤ 1-c)
    (a : ∃ᶠ i in atTop, Evidence M b k L p F c d ε i) :
    ∃ m ∈ S, ∃ᶠ i in atTop, ∃ u : ℤ, (u:ℝ)/span M i ∈ Set.Icc c d ∧
      δ < gain (M i) (b i) k (L i p) u m := by
  apply (frequently_exists_finset S).mp
  apply (a.and_eventually (priced_later (A.tests p))).mono
  rintro i ⟨⟨u,e,q⟩,b⟩
  obtain ⟨m,h,z⟩ := h.2.2 b ⟨e.1,e.2.trans w⟩ q
  exact ⟨m,h,u,e,z⟩

theorem detect (h : Detector F θ c ε S δ) (l : 0 < c) (w : d ≤ 1-c)
    (a : ∃ᶠ i in atTop, Evidence M b k L p F c d ε i) :
    ∃ m ∈ S, ∃ t ∈ Set.Icc c d, δ ≤ increase R p m t := by
  obtain ⟨m,e,b₁⟩ := one_mode A h w a
  obtain ⟨j,b₂,g⟩ := extraction_of_frequently_atTop b₁
  choose u y z using g
  obtain ⟨t,r,f,s,v⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => (u i:ℝ)/span M (j i)) y
  have q : t ∈ Set.Ioo (0:ℝ) 1 := ⟨l.trans_le r.1,r.2.trans_lt (by linarith only [w,l])⟩
  obtain ⟨x,o,i⟩ := fill_sample (fun i (x : ℤ) => (x:ℝ)/span M i) (b₂.comp s)
    (fun i => u (f i)) v (slotAt (span M) t) ((A.tests p).prices.samples t)
  refine ⟨m,e,t,r,ge_of_tendsto ((gain_converges A p m q (x:=x) o).comp
    (b₂.comp s).tendsto_atTop) (Eventually.of_forall ?_)⟩
  intro n
  simp only [Function.comp_apply] at i ⊢
  rw [i]
  exact (z _).le

#print axioms detect

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
