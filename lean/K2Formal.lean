import K2Pivot
import K2Align
import CITransport

/-! # Existence of the centered formal inverse in arbitrary codimension -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open KT3.JetEquations KT3.FlatPicard

namespace K2
variable {ι : Type} [Fintype ι] [Nonempty ι] {N : Edges U Torus}
    {B : Coordinates N ι} {F : Coefficients U ι} {d : ℕ}
    {cov : iSup U = ⊤} {cl : Cech.Closed N} {j₀ : J} {p₀ : Y}

variable [CompactSpace Y] [ConnectedSpace Y]

theorem advance (cov : iSup U = ⊤) (cl : Cech.Closed N) (hp : p₀ ∈ U j₀)
    (h : Infinite A B) (m : ℕ) (s : Stage A B m) :
    ∃ t : Stage A B (m+1), s.Follows t ∧
      (Resonant cov cl m → coeffAt (t.a j₀) p₀ m = 0) := by
  obtain ⟨v,hv⟩ := h (m+1)
  obtain ⟨w,hw,he⟩ := align_coeff cov (Nat.le_succ m) s.valid hv
  obtain ⟨a,ha⟩ := inverse_system hw.tangent
  let t : Stage A B (m+1) := ⟨w,a,hw,ha⟩
  have hl := Stage.next_of_match s t he
  obtain ⟨H,hH,hc⟩ := parallel_choice cov cl hp (coeffAt (a j₀) p₀ m)
  have hu := hw.shift_by hH
  obtain ⟨b,hb⟩ := inverse_system hu.tangent
  refine ⟨⟨_,b,hu,hb⟩,?_,?_⟩
  · intro j p hj e hd
    exact ((shift_inverse_coeff hw hH ha hb hj).1 e hd).trans (hl j p hj e hd)
  intro hr
  exact (shift_inverse_coeff hw hH ha hb hp).2.trans (sub_eq_zero.mpr (hc hr).symm)

theorem formal (cov : iSup U = ⊤) (cl : Cech.Closed N) (hp : p₀ ∈ U j₀)
    (h : Infinite A B) : ∃ F, Formal A B F ∧ Centered cov cl j₀ p₀ F := by
  obtain ⟨u,hu⟩ := h 0
  obtain ⟨a,ha⟩ := inverse_system hu.tangent
  exact Stage.assemble ⟨u,a,hu,ha⟩ (advance cov cl hp h)

theorem of_infinite_type [T2Space Y] {D : LineAtlas i (r+1)} (P : Cover D n U)
    (cov : iSup U = ⊤) (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (n+(r+1))) (by' : A.Pure n)
    (tr : IsTransverse i bx D.s) (hinf : InfiniteType i D.s) (hp : p₀ ∈ U j₀) :
    ∃ F, Formal A P.changes.coordinates F ∧ Centered cov (P.coherent cov).closed j₀ p₀ F := by
  apply formal cov _ hp
  exact (ideal_infinite_iff P.changes.hol).mp ((P.ambient_infinite_iff hi).mp
    ((P.infinite_iff hi bx by' tr cov).mp hinf))

end K2

end
end KT3.CI
#print axioms KT3.CI.K2.advance
#print axioms KT3.CI.K2.formal
#print axioms KT3.CI.K2.of_infinite_type
