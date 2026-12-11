open import Cubical.Foundations.Prelude

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon (ℓ : Level) where

open import Cubical.Foundations.Function

open import Cubical.WildCat.Base using (WildCat)
open import Cubical.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base

open import Cubical.LU2C.Pseudofunctor.NatTrans.Path using (PseudonatTrans≡)
open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.GpdEndo.Constructions ℓ

open import Cubical.WildCat.Instances.GpdEndo ℓ
import Cubical.WildCat.AsLU2C.Notation GpdEndoWildCat as Endo
open import Cubical.WildCat.Functor.Instances.GpdEndoComp ℓ
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Coherence ℓ
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure ℓ
open import Cubical.WildCat.Monoidal.Definition.Endpoints MonoidalStrGpdEndo
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc ℓ as Assoc

import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Object ℓ as Ob
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Hom ℓ as Hm
-- END VIBE

open WildNatTrans
open WildFunctor

-- BEGIN VIBE
private
  open Ob.Object using (pentagon-ob)

  module _ {F F′ G G′ H H′ K K′ : GpdEndo}
    (α : GpdEndoTrans F F′) (β : GpdEndoTrans G G′)
    (γ : GpdEndoTrans H H′) (δ : GpdEndoTrans K K′) where
    private
      module Algebra = Hm.Hom α β γ δ

      from = F , G , H , K
      to = F′ , G′ , H′ , K′
      S = ⊗pentagon-source .F-ob from
      T = ⊗pentagon-target .F-ob to
      f = ⊗pentagon-source .F-hom {from} {to} (α , β , γ , δ)
      g = ⊗pentagon-target .F-hom {from} {to} (α , β , γ , δ)
      r = f Endo.◃ pentagon-ob F′ G′ H′ K′
      s = pentagon-ob F G H K Endo.▹ g
      src = ⊗pentagonₗ-pasting {from} {to} (α , β , γ , δ)
      tgt = ⊗pentagonᵣ-pasting {from} {to} (α , β , γ , δ)
      actual : hGpd → PastingFrame
      actual = objectFrame {F = S} {G = T} src tgt r s

    private opaque
      unfolding compWild _⨾₁_ foldET
        Assoc.⊗assoc Assoc.⊗assoc-ob Assoc.⊗assoc-hom
        gpdEndo-id-left gpdEndo-id-right gpdEndo-associative-raw
        PseudonatTrans≡ componentPath Ob.Object.pentagon-ob Ob.Object.component Hm.Hom.algebra
      -- TODO: check vibe
      frameβ : (X : hGpd) → Algebra.algebra X .fst ≡ actual X
      frameβ X = refl

    -- TODO: check vibe
    flat-pasting : (X : hGpd) → Fill (evalFrame (actual X))
    flat-pasting X = subst (λ frame → Fill (evalFrame frame)) (frameβ X) (Algebra.algebra X .snd)

    -- TODO: check vibe
    pentagon-hom : Square (⊗pentagonₗ .N-hom (α , β , γ , δ)) (⊗pentagonᵣ .N-hom (α , β , γ , δ)) r s
    pentagon-hom = pastingSquare {F = S} {G = T} src tgt r s flat-pasting

-- TODO: check vibe
pentagon : ⊗pentagonₗ ≡ ⊗pentagonᵣ
pentagon = makeNatTransPath (funExt λ (F , G , H , K) → pentagon-ob F G H K)
  λ (α , β , γ , δ) → pentagon-hom α β γ δ
-- END VIBE
