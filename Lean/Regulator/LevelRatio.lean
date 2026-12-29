import LevelCover
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

variable {A : ℝ → Shape}

lemma Profile.follow (v : Profile a w g k f) (p : ∀ i, 0 < a i)
    (s : Tendsto a atTop (𝓝[>] 0)) (l : L ∈ sizes) (e : Follows A L) :
    Tendsto (fun i => normalized (beta g (a i)) k (w i) (A (a i))) atTop (𝓝 (f L)) := by
  have d : Tendsto (fun i => (i,A (a i))) atTop (boxes a L) :=
    tendsto_comap_iff.mpr (((tendsto_nhdsWithin_iff.mp s).1).prodMk_nhds (e _ p s))
  exact (v.2 _ l).2.comp d

def thermalValue (f : Period → ℝ) (t x y : ℝ) :=
  exp (2*f (cell t x y) - f (cell (2*t) x y))

lemma Profile.ratio (v : Profile a w g k f) (p : ∀ i, 0 < a i)
    (s : Tendsto a atTop (𝓝[>] 0)) (d : 0 < g) (r : 0 < t) (j : 0 < x) (u : 0 < y)
    (e : Follows A (cell t x y)) :
    Tendsto (fun i => thermal g k (A (a i)) (a i)) atTop (𝓝 (thermalValue f t x y)) := by
  have c := v.follow p s (cell_live r j u) e
  have b := v.follow p s (cell_live (by positivity : 0 < 2*t) j u) e.double
  exact (((c.const_mul 2).sub b).rexp).congr
    (fun i => (thermal_eq _ d (p i) k (w i)).symm)

def Settled (g : ℝ) (k : ℤ) (A : ℝ → Shape) :=
  ∃ z : ℝ, Tendsto (fun a => thermal g k (A a) a) (𝓝[>] 0) (𝓝 z)

lemma Settled.defect (m : Settled g k A) (e : Follows A (cell t x y))
    (d : 0 < g) (r : 0 < t) (j : 0 < x) (u : 0 < y)
    (b : Candidate g k f) (c : Candidate g k h) :
    SameDefect f h (cell t x y) (cell (2*t) x y) := by
  obtain ⟨_,z⟩ := m
  obtain ⟨_,_,p,s,v⟩ := b
  obtain ⟨_,_,p',s',v'⟩ := c
  have k := (tendsto_nhds_unique (v.ratio p s d r j u e) (z.comp s)).trans
    (tendsto_nhds_unique (z.comp s') (v'.ratio p' s' d r j u e))
  have h := exp_injective k
  unfold SameDefect
  linarith only [h]

end
end YMCS.Torus.ObservationGrid
