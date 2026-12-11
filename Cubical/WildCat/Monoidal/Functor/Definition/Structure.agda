open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Product
open import Cubical.WildCat.Product.Functor

open import Cubical.WildCat.Monoidal.Definition.Structure

module Cubical.WildCat.Monoidal.Functor.Definition.Structure
  {ℓC ℓC' ℓD ℓD' : Level}
  {C : WildCat ℓC ℓC'}
  {D : WildCat ℓD ℓD'} 
  (mStrC : MonoidalStr C)
  (mStrD : MonoidalStr D)
  (F : WildFunctor C D)
  where

private
  module C = MonoidalStr mStrC
  module D = MonoidalStr mStrD
  module F = WildFunctor F

record MonoidalFunctorStr 
  : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
  field
    F-𝟙 : D [ D.𝟙 , F.F-ob C.𝟙 ]
    F-⊗ : WildNatTrans (C × C) D
      (comp-WildFunctor (F ×₁ F) D._⊗_)
      (comp-WildFunctor C._⊗_ F)
