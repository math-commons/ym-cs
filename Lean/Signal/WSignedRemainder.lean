import WSignedDistinct
/-! Time reflection positivity after subtracting any finite set of continuum Fourier responses. -/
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

namespace SpectralOrder
open BandSignal
variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {G : ℝ → ℝ} {p : ℕ} (A : TorusLimit M b k L θ R)
    (g : Profile.Represents (span M) (Profile.curve M b k (fun i => boxSquare (M i) (L i p)))
      atTop G)
    (f : RefinesSpace M)

def remainder (G : ℝ → ℝ) (R : Responses) (p : ℕ) (S : Finset Index) (t : ℝ) :=
  G t - ∑ m ∈ S, (curve R p m t).re

include A g f in
theorem positive (S : Finset Index) : Valid (remainder G R p S) := by
  have u := A.tests p
  refine ⟨(u.interior g).continuous.sub (continuousOn_finsetSum _ (fun m _ => ?_)),?_⟩
  · exact Complex.continuous_re.comp_continuousOn ((A.continuous p p _ _).sub continuousOn_const)
  intro I _ z h
  let y := fun i j => slotAt (span M) (z j) i
  have dates : ∀ᶠ i in atTop, ∀ j, 0 ≤ y i j ∧ y i j + y i j < (M i 2).val :=
    eventually_all.mpr fun j => u.prices.early (h j)
  refine Time.Grid.closed_form (f:=atTop)
    (A:=fun i a c => kernel (M i) (b i) k (L i p) (y i a+y i c) 0 -
      ∑ m ∈ S, signal (M i) (b i) k (L i p) (y i a+y i c) (wave m)) ?_ ?_
  · filter_upwards [priced_later u,dates,distinct f S] with i a s d
    exact complement a (y i) s S d
  intro a c
  have e : z a+z c ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨add_pos (h a).1 (h c).1,by linarith only [(h a).2,(h c).2]⟩
  have near : Near (span M) atTop (fun i => y i a+y i c) (z a+z c) :=
    (u.prices.samples _).plus (u.prices.samples _)
  have v := ((u.actual g e near).sub_const (1:ℂ)).sub
    (tendsto_finsetSum S (fun m _ => mode_converges A p m e near))
  have r (m : Index) : ↑(curve R p m (z a+z c)).re = curve R p m (z a+z c) := by
    apply Complex.ext
    · rfl
    exact (Complex.nonneg_iff.mp (curve_pos A p m e)).2
  simp only [remainder,Complex.ofReal_sub,Complex.ofReal_sum,r,kernel,spatial,
    place_origin,across_diag]
  rw [sub_right_comm (↑(G _) : ℂ)]
  exact v

#print axioms positive
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
