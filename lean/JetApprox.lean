import JetRigidity
import JetPolynomial

/-! # Recovering the inverse coefficients by the residual of a finite polynomial -/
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


def CoeffHol (A : Atlas Y) (f : Site U → ℕ → ℂ) : Prop :=
  ∀ l, 0 < l → Hol A U (readBase (fun s => f s l))

def Prefix (f g : Site U → ℕ → ℂ) (m : ℕ) : Prop :=
  ∀ s l, 0 < l → l ≤ m → f s l = g s l

theorem at_good (hf : CoeffHol A f) (hj : p ∈ U j) (l : ℕ) (hl : 0 < l) :
    AX.Good (fun x => P.correctionAt f j x l) (i.val.base p) :=
  (hf l hl j _ (P.project ((P.trace j p).mpr hj)).1).comp (P.regular ((P.trace j p).mpr hj))

theorem at_axis (f : Site U → ℕ → ℂ) (hj : p ∈ U j) (l : ℕ) :
    P.correctionAt f j (i.val.base p) l = f ⟨j,p,hj⟩ l := by
  rw [correctionAt,P.retract hj,readBase,dite_eq_left hj]

def residual (f : Site U → ℕ → ℂ) (m : ℕ) (u : J → X → ℂ) (j : J) (x : X) :=
  P.w j x - Jet.poly (P.correctionAt f j x) m (u j x)

def Approx (f : Site U → ℕ → ℂ) (m : ℕ) (u : J → X → ℂ) :=
  P.Along (m+2) (P.residual f m u)

theorem residual_eq (h : Prefix f g m) (u : J → X → ℂ) :
    P.residual f m u = P.residual g m u := by
  funext j x
  unfold residual
  congr 1
  apply Jet.same_poly
  intro l hl hl'
  unfold correctionAt
  rw [show (fun s => f s l) = (fun s => g s l) from funext fun s => h s l hl hl']

theorem residual_succ (f : Site U → ℕ → ℂ) (m : ℕ) (u : J → X → ℂ) (j : J) (x : X) :
    P.residual f (m+1) u j x =
      P.residual f m u j x - P.correctionAt f j x (m+1) * u j x ^ (m+2) := by
  rw [residual,residual,Jet.next_poly,sub_add_eq_sub_sub]

theorem approx_any [CompactSpace Y] [ConnectedSpace Y] {cov : iSup U = ⊤}
    {cl : Cech.Closed N} (hn : P.Normalized N) (nt : NoTorsion cov N cl)
    (hu : P.JetSystem N m u) (hv : P.JetSystem N m v)
    (hf : CoeffHol A f) (ha : P.Approx f m u) : P.Approx f m v := by
  intro j p hj
  have ho : Order AX (i.val.base p) (P.w j) (m+2)
      (fun x => P.residual f m u j x - P.residual f m v j x) :=
    (Jet.poly_order (m := m) (b := P.correctionAt f j) (P.at_good hf hj)
      (hu.good j p hj) (hv.good j p hj) (P.jet_origin hu hj) (P.jet_origin hv hj)).mpr
      (P.rigid hn nt hv hu j p hj)
  apply ((ha j p hj).diff ho).congr
  exact Eventually.of_forall fun x => sub_sub_cancel _ _

theorem approx_zero (hu : P.JetSystem N 0 u) (f : Site U → ℕ → ℂ) : P.Approx f 0 u := by
  intro j p hj
  apply ((hu.linear j p hj).times (Jet.constant (-1))).congr
  exact Eventually.of_forall fun x => by simp [residual,Jet.poly]

theorem approx_next (hu : P.JetSystem N (m+1) u)
    (hf : CoeffHol A f) (ha : P.Approx f m u) :
    P.Approx f (m+1) u ↔ ∀ s, f s (m+1) = P.jetLead ha s := by
  have hd (j : J) (p : Y) (hj : p ∈ U j) :=
    P.at_good hf hj (m+1) (Nat.succ_pos m)
  have low : P.Along (m+2) (P.residual f (m+1) u) := by
    intro j p hj
    obtain ⟨a,ga,_,he⟩ := P.jet_unit hu hj
    obtain ⟨b,gb,hb⟩ := ha j p hj
    refine ⟨_,Jet.sub gb (Jet.mul (hd j p hj) (Jet.pow ga (m+2))),?_⟩
    filter_upwards [he,hb] with x hx hy
    rw [P.residual_succ,hy,hx,mul_pow]
    ring
  have eq (s : Site U) : P.jetLead low s = P.jetLead ha s - f s (m+1) := by
    rcases s with ⟨j,p,hj⟩
    obtain ⟨a,ga,ea,he⟩ := P.jet_unit hu hj
    obtain ⟨b,gb,hb⟩ := ha j p hj
    rw [P.jet_read ha hj gb hb,P.jet_read low hj
      (Jet.sub gb (Jet.mul (hd j p hj) (Jet.pow ga (m+2))))]
    · rw [ea,one_pow,mul_one,P.at_axis f hj]
    · filter_upwards [he,hb] with x hx hy
      rw [P.residual_succ,hy,hx,mul_pow]
      ring
  constructor
  · intro hh
    rintro ⟨j,p,hj⟩
    obtain ⟨b,hb,he⟩ := hh j p hj
    have hz : P.jetLead low ⟨j,p,hj⟩ = 0 := by
      rw [P.jet_read low hj (Jet.mul (P.jet_w hj) hb)]
      · rw [P.jet_zero hj,zero_mul]
      · filter_upwards [he] with x hx
        rw [hx,pow_succ (P.w j x) (m+2),mul_assoc]
    exact (sub_eq_zero.mp ((eq ⟨j,p,hj⟩).symm.trans hz)).symm
  · intro h
    exact P.raise_order low fun s => (eq s).trans (sub_eq_zero.mpr (h s).symm)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.at_good
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.residual_eq
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.approx_any
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.approx_zero
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.approx_next
