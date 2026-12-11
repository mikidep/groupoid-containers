open import Cubical.Foundations.Prelude 
open import Cubical.LU2C.Base
open import Cubical.LU2C.PropRestricts
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Instances.Types
open import Cubical.WildCat.AsLU2C.Instances
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels

module Cubical.LU2C.Instances.Groupoids (ℓ : Level) where

open import Cubical.WildCat.Base
open import Cubical.WildCat.FullSub renaming (⟨_⟩ to underlying)

-- BEGIN VIBE
HGpdWC = FullSubWildCat (TypeCat ℓ) isGroupoid
private module HGpdWC = WildCat HGpdWC
open HGpdWC using () renaming (ob to hGpd; Hom[_,_] to HGpd[_,_]) public

-- TODO: check vibe
Carrier : hGpd → Type ℓ
Carrier = underlying (TypeCat ℓ)
opaque
  unfolding underlying
  -- TODO: check vibe
  carrier-isGpd : (X : hGpd) → isGroupoid (Carrier X)
  carrier-isGpd = snd

-- END VIBE

HGpdIsGpdHom : {a b : hGpd}
  → isGroupoid (HGpd[ a , b ])
HGpdIsGpdHom {b = b} = isGroupoidΠ λ _ → carrier-isGpd b

HGpd : LU2C (ℓ-suc ℓ) ℓ
HGpd = PropRestricts (TypeCat ℓ) isGroupoid record where
  triangle f g = sym (lUnit _)
  pentagon f g h k = cong (refl ∙_) (sym (lUnit _))
  isGpdHom = HGpdIsGpdHom

module NotHGpd where
  open NotWC (TypeCat ℓ) public

module NotHGpdFunct {ℓD ℓD' : Level} 
  {D : WildCat ℓD ℓD'} 
  (F : WildFunctor HGpdWC D)
  where

  -- BEGIN VIBE
  open import Cubical.WildCat.AsLU2C.Functor.Notation {C = HGpdWC} {D} F public
  -- END VIBE
