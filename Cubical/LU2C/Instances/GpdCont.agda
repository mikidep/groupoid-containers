open import Cubical.Foundations.Prelude
open import Cubical.Container.GpdCont

open import Cubical.LU2C.Base
open import Cubical.LU2C.PropRestricts
open import Cubical.WildCat.Instances.Container

open import Cubical.WildCat.AsLU2C.Instances

module Cubical.LU2C.Instances.GpdCont where

open import Cubical.Foundations.GroupoidLaws

GpdContLU2C : LU2C (ℓ-suc ℓ-zero) ℓ-zero
GpdContLU2C = PropRestricts 
  ContainerWildCat 
  IsGpdCont
  record where
  triangle _ _ = sym (lUnit _)
  pentagon _ _ _ _ = cong (refl ∙_) (sym (lUnit _))
  isGpdHom {x = (F , isGpdF)} {y = (G , isGpdG)} = isGpd⇒ isGpdF isGpdG

