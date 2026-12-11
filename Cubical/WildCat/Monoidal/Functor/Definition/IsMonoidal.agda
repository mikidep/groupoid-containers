open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor

open import Cubical.WildCat.Monoidal.Definition.Structure

module Cubical.WildCat.Monoidal.Functor.Definition.IsMonoidal
  {ℓC ℓC' ℓD ℓD' : Level}
  {C : WildCat ℓC ℓC'}
  {D : WildCat ℓD ℓD'} 
  (mStrC : MonoidalStr C)
  (mStrD : MonoidalStr D)
  (F : WildFunctor C D)
  where

open import Cubical.WildCat.Monoidal.Functor.Definition.Structure mStrC mStrD F 
open import Cubical.WildCat.Monoidal.Functor.Definition.Endpoints

record IsMonoidal 
  : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
  field
    mStr : MonoidalFunctorStr
    F-⊗lUnit : F-⊗lUnitₗ mStr ≡ F-⊗lUnitᵣ mStr
    F-⊗rUnit : F-⊗rUnitₗ mStr ≡ F-⊗rUnitᵣ mStr
    F-⊗assoc : F-⊗assocₗ mStr ≡ F-⊗assocᵣ mStr
  open MonoidalFunctorStr mStr public

record IsStrongMonoidal 
  : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
  field
    isMonoidal : IsMonoidal
  open IsMonoidal isMonoidal public
  private module F-⊗ = WildNatTrans F-⊗
  field
    isIsoF-𝟙 : wildIsIso {C = D} F-𝟙
    isIsoF-⊗ : ∀ x y → wildIsIso {C = D} (F-⊗.N-ob (x , y))
