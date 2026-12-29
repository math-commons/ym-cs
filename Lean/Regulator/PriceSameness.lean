import PriceUnique
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

lemma Candidate.compare {F : Period → ℂ} (x : Candidate g k f) (z : 0 < g)
    (s : 0 < R) (w : Returns (thermalNode (R := R)) (partition g k) sizes F)
    (b : L ∈ sizes) : (change f R L : ℂ) = F L := by
  obtain ⟨_,a,_,h,u⟩ := x
  have e := (u.actual z h R s).1.2 L b
  letI := e.1
  have m : Tendsto realizes (along R a L) (approach thermalNode L) :=
    tendsto_comap_iff.mpr (shown R a L)
  exact tendsto_nhds_unique e.2 ((w.2 L b).2.comp m)

lemma PartitionLimit.unique (x : PartitionLimit k) (q : 0 < g) : UniquePrices g k := by
  obtain ⟨F,w,_⟩ := x zero_lt_one q
  intro f h u v
  exact u.1.identify v.1 zero_lt_one fun _ l => Complex.ofReal_injective
    ((u.compare q zero_lt_one w l).trans (v.compare q zero_lt_one w l).symm)

lemma CanonicalPrices.has (s : CanonicalPrices k) (q : 0 < g) : ∃ f, Candidate g k f := by
  let a (i : ℕ) := 1/((i:ℝ)+1)
  have p (i) : 0 < a i := by unfold a; positivity
  have v : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall p⟩
  obtain ⟨φ,f,u,x,y,_⟩ := s _ q _ p v
  exact ⟨f,x,_,fun i => p (φ i),v.comp u.tendsto_atTop,y⟩

end
end YMCS.Torus.ObservationGrid
