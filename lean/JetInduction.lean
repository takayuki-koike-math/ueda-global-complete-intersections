import JetApprox

/-! # Successive determination of all finite inverse coefficients

At each step we are free to choose an entirely new system of higher type.
The order comparison theorem transports its residual to every other choice. -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

variable {d m : ℕ} {u v : J → X → ℂ} {f g : Site U → ℕ → ℂ}
open KT3.Jet (Order)


structure Through (N : Edges U Torus) (m : ℕ) (f : Site U → ℕ → ℂ) : Prop where
  hol : CoeffHol A f
  fits : ∀ d, d ≤ m → ∀ u, P.JetSystem N d u → P.Approx f d u

theorem approx_transfer (h : Prefix f g m) (ha : P.Approx f m u) : P.Approx g m u := by
  unfold Approx at *
  rwa [← P.residual_eq h]

theorem lead_congr {a b : J → X → ℂ} (ha : P.Along d a) (hb : P.Along d b) (he : a = b) :
    P.jetLead ha = P.jetLead hb := by subst b; rfl

theorem through_zero (N : Edges U Torus) : P.Through N 0 (fun _ _ => 0) := by
  constructor
  · intro l _ j p _
    apply (Jet.constant 0).congr
    exact Eventually.of_forall fun y => by simp [readBase]
  · intro d hd u hu
    obtain rfl := Nat.eq_zero_of_le_zero hd
    exact P.approx_zero hu _

theorem prefix_unique (h : P.InfiniteType N) (hf : P.Through N m f)
    (hg : P.Through N d g) {l : ℕ} (hl : l ≤ m) (hl' : l ≤ d) :
    Prefix f g l := by
  induction l with
  | zero => intro s a ha hi; omega
  | succ l ih =>
    have prev := ih (by omega) (by omega)
    intro s k hk hkl
    by_cases le : k ≤ l
    · exact prev s k hk le
    have eq : k = l+1 := by omega
    subst k
    obtain ⟨u,hu⟩ := P.type_system h (l+1)
    have hv := P.truncate_type hu (Nat.le_succ l)
    have af := hf.fits l (by omega) u hv
    have ag := hg.fits l (by omega) u hv
    have ef := (P.approx_next hu hf.hol af).mp (hf.fits _ hl u hu)
    have eg := (P.approx_next hu hg.hol ag).mp (hg.fits _ hl' u hu)
    exact (ef s).trans ((congrFun (P.lead_congr af ag (P.residual_eq prev u)) s).trans (eg s).symm)

variable [CompactSpace Y] [ConnectedSpace Y] {cov : iSup U = ⊤}
    {cl : Cech.Closed N} (nt : NoTorsion cov N cl) (h : P.InfiniteType N)

include hn nt h in
theorem through_succ (hf : P.Through N m f) : ∃ g, P.Through N (m+1) g := by
  obtain ⟨u,hu⟩ := P.type_system h (m+1)
  have prev := hf.fits m le_rfl u (P.truncate_type hu (Nat.le_succ m))
  let g (s : Site U) (l : ℕ) := if l = m+1 then P.jetLead prev s else f s l
  have eq : Prefix f g m := by
    intro s l _ hl
    exact (ite_eq_right (show l ≠ m+1 by omega)).symm
  have hg : CoeffHol A g := by
    intro l hl
    by_cases hh : l = m+1
    · subst l
      simpa only [g,ite_eq_left rfl] using P.jet_hol prev
    · simpa only [g,ite_eq_right hh] using hf.hol l hl
  have updated := P.approx_transfer eq prev
  have ha : P.Approx g (m+1) u := by
    apply (P.approx_next hu hg updated).mpr
    intro s
    exact (ite_eq_left rfl).trans (congrFun (P.lead_congr prev updated (P.residual_eq eq u)) s)
  refine ⟨g,hg,?_⟩
  intro d hd v hv
  by_cases le : d ≤ m
  · exact P.approx_transfer (fun s k hk hkd => eq s k hk (hkd.trans le)) (hf.fits d le v hv)
  obtain rfl : d = m+1 := by omega
  exact P.approx_any hn nt hu hv hg ha

include hn nt h in
theorem through_all (m : ℕ) : ∃ f, P.Through N m f := by
  induction m with
  | zero => exact ⟨_,P.through_zero N⟩
  | succ m ih =>
    obtain ⟨_,hf⟩ := ih
    exact P.through_succ hn nt h hf

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.prefix_unique
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.through_succ
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.through_all
