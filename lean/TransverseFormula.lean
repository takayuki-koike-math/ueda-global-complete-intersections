import TopSlotSign
import TransverseSerre

/-! # The normal-first trace of a holomorphic section times an antiholomorphic form -/

open CategoryTheory TopologicalSpace Opposite Set
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection TopSlot
open KT3.CanonicalDual
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 490000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterII.Ringed Descent.Frame
namespace KT3.DolbeaultExt
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n q : ℕ}
  {f : Y ⟶ X} {U V : Opens X} {b : AX.Pure m} {c : A.Pure n}
  {E : HolBundle.Object AX 1} {F : HolBundle.Object A 1}
  {M : Serre.Coefficients AX} {N : Serre.Coefficients A}
  {i : A.object ⟶ AX.object}
  (b : AX.Pure m) (c : A.Pure n) (e : M ≅ E.sheaf) (u : N ≅ F.sheaf)
  (hf : A.Regular AX i.val.base)
  (L : Serre.twist b M ⟶ (Modules.direct i.val.toShHom).obj (Serre.twist c N))
namespace Extension

theorem on_wedge {k : ℕ} (h : m = n+k) (v : (dualPresentation E).Form U m q)
    (a : (dualPresentation E).Display) (ha : a.base ≤ U) (d : (dualPresentation F).Display)
    (l : d.base ≤ pre i.val.base a.base)
    (s : sec (Serre.twist b M) a.base)
    (β : Local a.domain) (hβ : β ∈ degree a.domain 0 q)
    (hv : v.val ⟨a,ha⟩ 0 = (encodeTwist b e a.base s).val ⟨a,le_rfl⟩ 0 * β) :
    ((morphism b c e u hf L).onOpen q U v).val ⟨d,l.trans (BaseMap.mono i.val.base ha)⟩ 0 =
      (-1 : ℂ)^(k*q) • ((encodeTwist c u (pre i.val.base a.base)
        (L.val.app (op a.base) s)).val ⟨d,l⟩ 0 * pull (Display.along_substitution hf d a l) β) := by
  rw [extends_map b c e u hf L _ _ v a ha d l,hv,send_section b c e u hf L a d l s]
  apply evaluate_ext
  intro z hz
  have hx : i.val.base (d.e.symm z) ∈ a.base := l (d.from_domain hz)
  have hd : m = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source hx))
  have ht : (encodeTwist b e a.base s).val ⟨a,le_rfl⟩ 0 ∈ degree a.domain a.dim 0 :=
    hd ▸ Form.degree (encodeTwist b e a.base s) a le_rfl 0
  exact congrArg _ (send_hol_drop (Display.along_substitution hf d a l)
    (Form.degree (image b c e u L a) d l 0) ht hβ (hd.symm.trans h))

end Extension
end
end KT3.DolbeaultExt

open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

open SerreRestriction ResidueCohomology
open ResidueStalks (includePole)
open ResidueStalks.Global (residue adapted exact_sequence)


open DolbeaultExt Descent.Frame
namespace Transverse

omit [CompactSpace X] [CompactSpace Y] [T2Space Y] [PreconnectedSpace X] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem trace_wedge (v : PoleForm hi bx by')
    (a : (dualPresentation (idealBundle hi bx by')).Display)
    (d : (dualPresentation (line A)).Display) (l : d.base ≤ pre i.val.base a.base)
    (s : sec (pole i bx) a.base)
    (β : Local a.domain) (hβ : β ∈ degree a.domain 0 q)
    (hv : v.val ⟨a,le_top⟩ 0 =
      (encodeTwist bx (idealIso hi bx by') a.base s).val ⟨a,le_rfl⟩ 0 * β) :
    (trace hi v).val ⟨d,le_top⟩ 0 =
      (encodeTwist by' (iso A) (pre i.val.base a.base)
        ((residue hi bx by').val.app (op a.base) s)).val ⟨d,l⟩ 0 *
          pull (Display.along_substitution (Atlas.regular_of_morphism i) d a l) β := by
  have he := Extension.on_wedge (i := i) bx by' (idealIso hi bx by') (iso A)
    (Atlas.regular_of_morphism i) (residue hi bx by') (k := 1) rfl v a le_top d l s β hβ hv
  rw [one_mul] at he
  refine (congrArg (fun t => sign q • t) he).trans ?_
  rw [smul_smul,← show sign q = (-1:ℂ)^q from rfl,sign_sq,one_smul]

end Transverse
end
end KT3.LaurentFamily
#print axioms KT3.DolbeaultExt.Extension.on_wedge
#print axioms KT3.LaurentFamily.Transverse.trace_wedge
