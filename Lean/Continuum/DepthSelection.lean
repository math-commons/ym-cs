import DepthReserve
import LocalWindows

/-! Apply the reserve to the iterated family and its actual domain. -/
set_option autoImplicit false
namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} {P S : ∀ i, Map (M i) (M (i+1))}
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    {x : ∀ i, Family (M i)}
    {K₀ L K C d : ℝ} {h : ℕ} {D E η : ℝ}


theorem iterate_reserve (P S : ∀ i, Map (M i) (M (i+1)))
    (g : ∀ i, Family (M i) → Addition (M (i+1))) (x₀ : Family (M 0))
    (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (u : Window s A ε K₀ L K C d h)
    (linear : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))
    (hr : ρ ≠ 0) (initial : fits hs x₀ K₀) (z0 : ∀ y, Scalar.value (x₀ y) 0 = 0)
    (inv : ∃ D, Invariant D ρ x₀)
    (add : ∀ i < N, Supplies hs ρ K L (S i) (g i)) :
    ∀ n ≤ N, RealStored hs ρ (3*K/4) (iterate S g x₀ n) := by
  obtain ⟨D₀,p⟩ := inv
  let x := iterate S g x₀
  let f := fun i => g i (x i)
  let dom : ∀ i, Domain (M i) := Nat.rec (motive := fun i => Domain (M i)) D₀
    fun i E => outputDomain hs ρ L (S i) (f i) E
  have b := Window.reserve P S x (fun i => (f i).rows) (fun i => (f i).removed)
    (fun i => (f i).factor) dom u hr c linear initial z0 p
    (fun i y a t => ⟨rfl,(add i y).choose a t⟩)
  exact fun i hi => ⟨(b i hi).1,dom i,(b i hi).2⟩

end
end YMCS.AnalyticHistory
