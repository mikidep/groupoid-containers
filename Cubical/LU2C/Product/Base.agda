module Cubical.LU2C.Product.Base where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma renaming (_×_ to _×'_)

open import Cubical.LU2C.Base
import Cubical.WildCat.Product as W

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

open LU2C
open IsLU2C
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Prelude.Square
open import Prelude.ExtraGpdLaws

-- BEGIN VIBE
private
  -- TODO: check vibe
  productParts : (C : LU2C ℓC ℓC') (D : LU2C ℓD ℓD') → MkLU2C
  productParts C D .MkLU2C.str = LU2C.str C W.× LU2C.str D 
  productParts C D .MkLU2C.isLU2C .triangle _ _ = 
    ΣSquare 
      ( congFunct fst _ _ ∙ (LU2C.isLU2C C) .triangle _ _ 
      , congFunct snd _ _ ∙ (LU2C.isLU2C D) .triangle _ _
      )
  productParts C D .MkLU2C.isLU2C .pentagon _ _ _ _ = 
    ΣSquare 
      ( congFunct fst _ _ 
        ∙ ∙l congFunct fst _ _ 
        ∙ (LU2C.isLU2C C) .pentagon _ _ _ _
        ∙ sym (congFunct fst _ _)
      , congFunct snd _ _ 
        ∙ ∙l congFunct snd _ _ 
        ∙ (LU2C.isLU2C D) .pentagon _ _ _ _
        ∙ sym (congFunct snd _ _)
      )
  productParts C D .MkLU2C.isLU2C .isGpdHom = isGroupoid× (LU2C.isGpdHom C) (LU2C.isGpdHom D)

-- TODO: check vibe
_×_ : (C : LU2C ℓC ℓC') (D : LU2C ℓD ℓD') → LU2C _ _
C × D = mkLU2C (productParts C D)
-- END VIBE
