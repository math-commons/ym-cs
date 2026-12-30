import WSignedAnchor
/-! The excess inequality passes to the same sharp-square limit without any spatial tightness assumption. -/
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
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {W : ℕ → ℕ → ℝ → ℂ} {p : ℕ} {m : Index} {x : ℕ → ℤ}
    (A : TorusLimit M b k L θ R)
    (w : Records M b k (sidesWithPoint L) (weightsWithPoint M) W)

def sharp (W : ℕ → ℕ → ℝ → ℂ) (p : ℕ) (t : ℝ) := (W (2*p) (2*p) t).re

include A w in
lemma sharp_rep (p : ℕ) :
    Profile.Represents (span M)
      (Profile.curve M b k (fun i => boxSquare (M i) (L i p))) atTop (sharp W p) := by
  intro s e x h
  have r := (point_power w p ⟨s,e⟩ h).add_const (1:ℝ)
  simp only [sub_add_cancel] at r
  refine r.congr' ?_
  filter_upwards [priced_later (A.tests p)] with i v
  change (spatial _ _ _ _ _).re+1 = _
  rw [spatial_origin v.box v.inv,sub_add_cancel]
  rfl

include A w in
lemma sharp_bound (p : ℕ) (m : Index) (e : t ∈ Set.Ioo (0:ℝ) 1) (r : ℝ) :
    2*r*increase R p m t - r^2*(curve R p m t).re ≤
      2*(sharp W p t-sharp W p (1/2)) := by
  obtain ⟨l,a,b₁⟩ := padding e
  have s := (A.tests p).prices.samples t
  have c := center_near A
  have v := ((gain_converges A p m e s).const_mul (2*r)).sub
    ((Complex.continuous_re.continuousAt.tendsto.comp (mode_converges A p m e s)).const_mul (r^2))
  have d := ((point_power w p ⟨t,e⟩ s).sub
    (point_power w p ⟨1/2,by constructor <;> norm_num⟩ c)).const_mul 2
  simp only [sub_sub_sub_cancel_right] at d
  refine le_of_tendsto_of_tendsto v d ?_
  filter_upwards [priced_later (A.tests p),s.band (δ:=pad t) (by linarith) (by linarith)]
    with i price h
  obtain ⟨u,j⟩ := h.bounds (M i 2).pos l
  exact point_inequality price u j m r

#print axioms sharp_rep
#print axioms sharp_bound

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
