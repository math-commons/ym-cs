import LocalAddition
open Filter Finset Topology
open scoped Classical
namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
noncomputable section
variable {M : ℕ → Shape} (P S : ∀ i, Map (M i) (M (i+1)))
  {s ε A ρ : ℝ} {hs : 0 < s} {N : ℕ} {K₀ L K C d : ℝ} {h : ℕ}
  (g : ∀ i, Family (M i) → Addition (M (i+1)))
  (x₀ : Family (M 0))

def iterate : ∀ i, Family (M i) :=
  Nat.rec (motive := fun i => Family (M i)) x₀
    fun i x => (S i).run x + (g i x).rows

def RealStored (hs : 0 < s) (ρ K : ℝ) {H : Shape} (x : Family H) :=
  Stored hs ρ K x ∧ ∃ D, Invariant D ρ x

def Accounts (hs : 0 < s) (ρ L : ℝ) {H H' : Shape} (P : Map H H') (x : Family H)
    (f : Addition H') (y : Family H') :=
  IntegralRow hs ρ L f.rows f.removed f.factor ∧
  ∀ u, Complex.exp ((dropped P x + f.removed) + total y u) =
    Complex.exp (oldAt P x u) * f.factor u

theorem local_windows
    (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (u : Window s A ε K₀ L K C d h)
    (linear : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))
    (hr : ρ ≠ 0) (initial : fits hs x₀ K₀) (z0 : ∀ y, Scalar.value (x₀ y) 0 = 0)
    (inv : ∃ D, Invariant D ρ x₀)
    (add : ∀ i < N, Supplies hs ρ K L (S i) (g i)) :
    let x := iterate S g x₀
    (∀ n ≤ N, RealStored hs ρ K (x n)) ∧
    ∀ i < N, Accounts hs ρ L (S i) (x i) (g i (x i)) (x (i+1)) := by
  obtain ⟨D₀,p⟩ := inv
  let x := iterate S g x₀
  let f := fun i => g i (x i)
  let D : ∀ i, Domain (M i) := Nat.rec (motive := fun i => Domain (M i)) D₀
    fun i E => outputDomain hs ρ L (S i) (f i) E
  obtain ⟨b,w⟩ := windows P S c x u linear (fun i => (f i).rows)
    (fun i => (f i).removed) (fun i => (f i).factor) D hr initial z0 p
    (fun i y a t => ⟨rfl,(add i y).choose a t⟩)
  refine ⟨fun n z => ⟨(b n z).1,D n,(b n z).2⟩,fun i y => ⟨?_,w i y⟩⟩
  exact ((add i y).choose (b i y.le).1.1 (b i y.le).2).2.1

end
end YMCS.AnalyticHistory
