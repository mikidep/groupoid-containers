open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma renaming (_×_ to _×'_)

open import Cubical.LU2C.Base
import Cubical.WildCat.Product as W

module Cubical.LU2C.Product.Base 
  {ℓC ℓC' ℓD ℓD' : Level}
  (C : LU2C ℓC ℓC') (D : LU2C ℓD ℓD')
  where

open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Prelude.Square
open import Prelude.Shapes.Pentagon

private module C = LU2C C
private module D = LU2C D

_×_ : LU2C _ _
_×_ = record where
  -- BEGIN VIBE
  fst' = (C .fst) W.× (D .fst)
  -- END VIBE
  snd' = record where
    triangle _ _ = ΣSquare 
      ( congFunct fst _ _ ∙ C.triangle _ _ 
      , congFunct snd _ _ ∙ D.triangle _ _
      )
    pentagon _ _ _ _ = ΣSquare 
      ( congPentagon fst (C.pentagon _ _ _ _)
      , congPentagon snd (D.pentagon _ _ _ _)
      )
    isGpdHom = isGroupoid× C.isGpdHom D.isGpdHom
  fst = fst' 
  snd = snd' 
