open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal
open import Cubical.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.Product 

open import Cubical.Container.Base
import Cubical.Container.Constructions as CC

open import Cubical.WildCat.Instances.Container

module Cubical.WildCat.Monoidal.Instances.Container where

open CC.Extent 
open CC.Monoidal
open CC.Morphisms

open import Cubical.Foundations.Function

open import Cubical.WildCat.Monoidal.Instances.Container.Reassoc using (reassoc-refl)
import Cubical.WildCat.Monoidal.Definition.Endpoints as Endpoints

private module MStrComps where
  _⊗_ : WildFunctor 
    (ContainerWildCat × ContainerWildCat) 
    ContainerWildCat
  _⊗_ = record where
    F-ob = uncurry _⨾₀_
    F-hom = uncurry _⨾₁_
    F-id = refl
    F-seq _ _ = refl

  𝟙 : Container
  𝟙 = 𝕀

  ⊗lUnit : WildNatIso _ _ (restrFunctorₗ _⊗_ 𝕀) (idWildFunctor _)
  ⊗lUnit = record where
    trans = record where
      N-ob X = ⨾lUnit {X}
      N-hom f = refl
    isIs F = record where
      inv' = ⨾lUnit⁻ {F}
      sect = refl
      retr = refl

  ⊗rUnit : WildNatIso _ _ (restrFunctorᵣ _⊗_ 𝕀) (idWildFunctor _)
  ⊗rUnit = record where
    trans = record where
      N-ob X = ⨾rUnit {X}
      N-hom f = refl
    isIs F = record where
      inv' = ⨾rUnit⁻ {F}
      sect = refl
      retr = refl

  ⊗assoc : WildNatIso _ _ (assocₗ _⊗_) (assocᵣ _⊗_)
  ⊗assoc = record where
    trans = record where
      N-ob (F , G , H) = ⨾assoc {F} {G} {H}
      N-hom f = refl
    isIs (F , G , H) = record where
      inv' = ⨾assoc⁻ {F} {G} {H}
      sect = refl
      retr = refl

isMonoidalContainer : IsMonoidalWildCat ContainerWildCat
isMonoidalContainer = record where
  mStr = record where 
    open MStrComps using 
      ( _⊗_   
      ; 𝟙     
      ; ⊗assoc
      ; ⊗lUnit
      ; ⊗rUnit
      )
  ⊗triangle = makeNatTransPath
    {α = Endpoints.⊗triangleₗ mStr} {β = Endpoints.⊗triangleᵣ mStr}
    refl λ {x} {y} fg →
      reassoc-refl
        (Endpoints.⊗triangleₗ-pasting mStr {x} {y} fg)
        (Endpoints.⊗triangleᵣ-pasting mStr {x} {y} fg)
        refl refl
  ⊗pentagon = makeNatTransPath
    {α = Endpoints.⊗pentagonₗ mStr} {β = Endpoints.⊗pentagonᵣ mStr}
    refl λ {x} {y} fghk →
      reassoc-refl
        (Endpoints.⊗pentagonₗ-pasting mStr {x} {y} fghk)
        (Endpoints.⊗pentagonᵣ-pasting mStr {x} {y} fghk)
        refl refl

ContainerMonCat : MonoidalWildCat _ _
ContainerMonCat = foldMC (ContainerWildCat , isMonoidalContainer)
