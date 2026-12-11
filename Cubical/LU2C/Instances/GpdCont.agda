open import Cubical.Foundations.Prelude
open import Cubical.Container.GpdCont

open import Cubical.LU2C.Base
open import Cubical.LU2C.PropRestricts
import Cubical.WildCat.FullSub as FullSub
open import Cubical.WildCat.Base using (WildCat)
open import Cubical.WildCat.Instances.Container

open import Cubical.WildCat.AsLU2C.Instances

module Cubical.LU2C.Instances.GpdCont where

open import Cubical.Foundations.GroupoidLaws

-- BEGIN VIBE
private opaque
  unfolding FullSub.⟨_⟩
  -- TODO: check vibe
  hom-isGpd : {x y : GpdContΣ} → isGroupoid
    (WildCat.Hom[_,_] (FullSub.FullSubWildCat ContainerWildCat IsGpdCont) x y)
  hom-isGpd {x = F , gF} {y = G , gG} = isGpd⇒ gF gG
-- END VIBE

GpdContLU2C : LU2C (ℓ-suc ℓ-zero) ℓ-zero
GpdContLU2C = PropRestricts ContainerWildCat IsGpdCont record where
  triangle _ _ = sym (lUnit _)
  pentagon _ _ _ _ = cong (refl ∙_) (sym (lUnit _))
  isGpdHom {x} {y} = hom-isGpd {x} {y}

