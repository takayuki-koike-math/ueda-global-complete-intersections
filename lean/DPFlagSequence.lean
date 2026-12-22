import DPCommutingFlag

/-! # §5. The divisor sequence of the flag for every integer exponent

Line.zpower uses the dual for negative exponents. The maps are the ideal
inclusion and the restriction to the cut, under the line identifications
from the divisor and the restriction of the polarization.
-/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section
open AnalyticGeometry AnalyticGeometry.Cartier.Pullback KT3.IdealSequence CLPT

namespace Divisor
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {L : HolBundle.Object AX 1} {N : HolBundle.Object A 1}

def timesIsoInt (hI : Modules.Invertible (sheaf i))
    (hL : Line.cl L = -lineClass (sheaf i) hI) (a : ℤ) :
    (Line.zpower L (a-1)).sheaf ≅ K (Line.zpower L a).sheaf (sheaf i) := by
  apply Classical.choice
  apply (class_eq_iff (Line.zpower L (a-1)).rank
    (Framing.invertible_tensor (Line.zpower L a).rank hI)).mp
  refine Eq.trans ?_ (Framing.remark_3_104_tensor (Line.zpower L a).rank hI).symm
  change Line.cl (Line.zpower L (a-1)) = Line.cl (Line.zpower L a) +
    (show Pic (InternalHom.space AX.functions) from lineClass (sheaf i) hI)
  rw [Line.zpower_class,Line.zpower_class,sub_smul,one_smul,sub_eq_add_neg,hL,neg_neg]

def traceIsoInt (hr : Intersection.restrictLine i (Line.cl L) = Line.cl N) (a : ℤ) :
    image i (Line.zpower L a).sheaf ≅ ImageComparison.direct i (Line.zpower N a).sheaf := by
  apply (Modules.direct i.val.toShHom).mapIso
  apply Classical.choice
  apply (class_eq_iff (FramePullback.invertible (ringed i) (Line.zpower L a).rank)
    (Line.zpower N a).rank).mp
  refine (Intersection.restrict_apply i (Line.zpower L a).rank).symm.trans ?_
  change Intersection.restrictLine i (Line.cl (Line.zpower L a)) = Line.cl (Line.zpower N a)
  rw [Line.zpower_class,Line.zpower_class,map_zsmul,hr]

end Divisor

namespace Cut

variable {S T : Stage} {d : ℕ} (C : Cut S T d)

/-- The three sheaves in the flag sequence with its specified inclusion. -/
structure IntegerStep (C : Cut S T d) (a : ℤ) where
  mult : (Line.zpower T.L (a-1)).sheaf ⟶ (Line.zpower T.L a).sheaf
  restrict : (Line.zpower T.L a).sheaf ⟶ ImageComparison.direct C.i (Line.zpower S.L a).sheaf
  zero : mult ≫ restrict = 0
  seq : (ShortComplex.mk mult restrict zero).ShortExact

def integerStep (a : ℤ) : C.IntegerStep a := by
  let := C.t2
  let := C.countable
  have hI := rank_one C.closed C.large C.small
  have hL : Line.cl T.L = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small T.L.rank C.simple C.zeros
  let e := Divisor.timesIsoInt hI hL a
  let u := Divisor.traceIsoInt C.line a
  let M := Line.zpower T.L a
  exact {
    mult := e.hom ≫ base hI.finite M.sheaf
    restrict := Divisor.restrict C.i M.sheaf ≫ u.hom
    zero := Divisor.zero hI M.rank e u
    seq := Divisor.short C.closed hI M.rank e u }

theorem flag_sequence (a : ℤ) :
    (ShortComplex.mk (C.integerStep a).mult (C.integerStep a).restrict
      (C.integerStep a).zero).ShortExact :=
  (C.integerStep a).seq

private theorem same_map {X : Type*} [Category X] {A B I M : X} (f : I ⟶ M) (e : A = B)
    (h : Nonempty (A ≅ I)) (k : Nonempty (B ≅ I)) :
    HEq ((Classical.choice h).hom ≫ f) ((Classical.choice k).hom ≫ f) := by
  subst B
  rfl

/-- On positive powers the maps specialize to those used for Lemma 5.2. -/
theorem positive_maps (a : ℕ) :
    HEq (C.integerStep (.ofNat (a+1))).mult (C.step.mult a) ∧
    (C.integerStep (.ofNat (a+1))).restrict = C.step.restrict a := by
  refine ⟨?_,rfl⟩
  unfold integerStep step Divisor.timesIsoInt Divisor.timesIso
  dsimp only
  apply same_map
  exact congrArg (fun z => (Line.zpower T.L z).sheaf)
    (show (↑(a+1 : ℕ) : ℤ) - 1 = ↑a by omega)

end Cut

namespace Down
open CurveIndex Cartier Cartier.Twist Principal PointBlowup
attribute [local instance] CurveIndex.carrierCompact

variable {r : ℕ} (V : Fin (r+2) → Stage)
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))
    (U : ℕ → Stage)
    (π : ∀ k, ∀ hk : k < r+1, (U k).A.object ⟶ (V (Fin.succ ⟨k,hk⟩)).A.object)
    [∀ j, T2Space (V j).X] [∀ j, CompactSpace (V j).X]
    [SecondCountableTopology (V 0).X] (q : (V 0).X)
    (c : Charts V cuts q)
    (w : ∀ k, ∀ hk : k < r+1, Realizes (V (Fin.succ ⟨k,hk⟩)) (c k hk) (U k) (π k hk))

include w in
/-- All the exact sequences on the same flag of strict transforms.
The cut indexed by k here is the inclusion X_{k+1} into X_{k+2}. -/
theorem upper_flag_exact (b : (V 0).A.Pure 1) :
    ∃ L : HolBundle.Object (V 0).A 1,
      Line.cl L = (show Picard.Classes (V 0).A.object from Line.cl (V 0).L) -
        pic (pointDivisor (V 0).A.manifold ((V 0).A.pure_iff.mpr b) q) ∧
      ∃ D : Upper V U L, Squares V cuts U π L D ∧
        ∀ k, ∀ hk : k < r+1, ∀ a : ℤ,
          (ShortComplex.mk ((D k hk).integerStep a).mult ((D k hk).integerStep a).restrict
            ((D k hk).integerStep a).zero).ShortExact := by
  obtain ⟨L,hL,D,hD⟩ := upper_flag V cuts U π q c w b
  exact ⟨L,hL,D,hD,fun k hk a => (D k hk).flag_sequence a⟩

end Down
end
end KT3.CI.DP

#print axioms KT3.CI.DP.Divisor.timesIsoInt
#print axioms KT3.CI.DP.Divisor.traceIsoInt
#print axioms KT3.CI.DP.Cut.integerStep
#print axioms KT3.CI.DP.Cut.flag_sequence
#print axioms KT3.CI.DP.Cut.positive_maps
#print axioms KT3.CI.DP.Down.upper_flag_exact
