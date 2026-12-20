import LineReduction
import ResidueAtlasStalk
import PoleInclusion

/-! # The sheaf quotient by regular forms and its identification by local residues -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical nonZeroDivisors
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Coherence
open KT3.IdealSequence KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace KT3.ResidueStalks
noncomputable section

section Lines
variable {Z : Type} [TopologicalSpace Z] {B : Atlas Z} {n : ℕ}

theorem scalar_rank (B : Atlas Z) : Modules.Rank (trivial B) 1 :=
  RankDescent.rank_of_iso (iso B) (line B).rank

theorem omega_rank (b : B.Pure n) : Modules.Rank (Tangent.omega b n) 1 := by
  have h : Modules.Rank (Tangent.omega b n) (n.choose n) := (Tangent.forms b n).rank
  rwa [Nat.choose_self] at h

theorem twist_rank (b : B.Pure n) {M : Serre.Coefficients B} (h : Modules.Rank M 1) :
    Modules.Rank (Serre.twist b M) 1 := by
  let E := HolBundle.Gluing.ofModule (A := B) h
  let D := HolBundle.Presentation.Dual.bundle E.data
  have hh : Modules.Rank (Tangent.omegaWith b n D) (n.choose n * 1) :=
    (Tangent.valued b n D).rank
  rw [Nat.choose_self,one_mul] at hh
  exact RankDescent.rank_of_iso (Serre.twistSheaf b (HolBundle.Gluing.sectionIso (A := B) h)) hh

end Lines
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {d : ℕ} {bx : AX.Pure (d+1)} {by' : A.Pure d} {i : A.object ⟶ AX.object}
    [T2Space X] [SecondCountableTopology X] (hi : ClosedEmbedding.Presentation i)

include hi by' in
theorem pole_rank : Modules.Rank (pole i bx) 1 := twist_rank bx (rank_one hi bx by')

include hi by' in
theorem pole_quotient :
    (ShortComplex.mk (includePole i bx) (cokernel.π (includePole i bx))
      (cokernel.condition _)).ShortExact :=
  DefiningIdeal.quotient_short (J := defining i) (rank_one hi bx by') (omega_rank bx)
    (scalar_rank AX).finite

namespace ResidueAtlas

variable (D : ResidueAtlas i bx by')
include hi in
theorem adapted : Adapted (includePole i bx) D.residue := by
  intro x
  obtain ⟨w,_,he,a,b,hb⟩ := DefiningIdeal.coords (J := defining i) (rank_one hi bx by')
    (omega_rank bx) (scalar_rank AX).finite x
  obtain ⟨e,hq⟩ := DefiningIdeal.quotient_read ((defining i).atPoint x) b
    (TensorStalk.pointMap x D.residue) (D.surjective hi x) (D.ker_iff x b)
  exact ⟨w,he,⟨a.toAddEquiv,b.toAddEquiv,e.toAddEquiv,hb,hq⟩⟩

theorem exact_residue : (ShortComplex.mk (includePole i bx) D.residue
    (composite hi (D.adapted hi).frames)).ShortExact :=
  short hi (D.adapted hi).frames

end ResidueAtlas
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.pole_rank
#print axioms KT3.ResidueStalks.pole_quotient
#print axioms KT3.ResidueStalks.ResidueAtlas.adapted
#print axioms KT3.ResidueStalks.ResidueAtlas.exact_residue
