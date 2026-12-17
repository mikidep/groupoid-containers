open import Cubical.Foundations.Prelude 
open import Cubical.LU2C.Base
open import Cubical.LU2C.PropRestricts
open import Cubical.WildCat.Instances.Types
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels

module Cubical.LU2C.Instances.Groupoids (ℓ : Level) where

-- BEGIN VIBE
open import Cubical.WildCat.FullSub
-- TODO: check vibe
hGpd = hGroupoid ℓ

HGpd : LU2C (ℓ-suc ℓ) ℓ
HGpd = PropRestricts (TypeCat ℓ) isGroupoid record where
  triangle f g = sym (lUnit _)
  pentagon f g h k = cong (refl ∙_) (sym (lUnit _))
  isGpdHom = HGpdIsGpdHom
  where
  opaque
    unfolding ⟨_⟩
    -- TODO: check vibe
    HGpdIsGpdHom : {a b : hGroupoid ℓ} → isGroupoid (⟨ a ⟩ → ⟨ b ⟩)
    HGpdIsGpdHom {b = b} = isGroupoidΠ λ _ → b .snd
-- END VIBE
