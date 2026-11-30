open import Cubical.Foundations.Prelude
open import Cubical.Container.GpdCont
open import Cubical.LU2C.Base

open import Cubical.WildCat.Instances.GpdCont

open import Cubical.WildCat.AsLU2C.Instances

module Cubical.LU2C.Instances.GpdCont where

open import Cubical.Foundations.GroupoidLaws

GpdContLU2C : LU2C _ _
GpdContLU2C = foldC record where
  str = GpdContWildCat
  isLU2C = record where
    triangle _ _ = sym (lUnit _)
    pentagon _ _ _ _ = cong (refl ∙_) (sym (lUnit _))
    isGpdHom {a = (F , isGpdF)} {b = (G , isGpdG)} = isGpd⇒ isGpdF isGpdG

