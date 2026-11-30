open import Cubical.Foundations.Prelude

module Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Object where

open import Cubical.Foundations.Function

open import Cubical.WildCat.Base using (_[_,_])
open import Cubical.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.Instances.Types using (TypeCat)
import Cubical.WildCat.AsLU2C.Notation (TypeCat ℓ-zero) as GroupoidMaps

open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.LU2C.Pseudofunctor using (unfoldF; foldF)
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base using (unfoldT; foldT)
open import Cubical.LU2C.Instances.Groupoids ℓ-zero
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero
open import Cubical.LU2C.GpdEndo.Constructions ℓ-zero

open import Cubical.WildCat.Instances.GpdEndo
open import Cubical.WildCat.Functor.Instances.GpdEndoComp
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure
open import Cubical.WildCat.Monoidal.Definition.Endpoints MonoidalStrGpdEndo
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc ℓ-zero as Assoc
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Pasting

open import Cubical.WildCat.Base using (WildCat)

open WildNatTrans
open WildFunctor
open GroupoidMaps using (_⋆_; id)

-- BEGIN VIBE
module Object (F G H K : GpdEndo) where
  private
    module F = GpdEndo F
    module G = GpdEndo G
    module H = GpdEndo H
    module K = GpdEndo K
    module GHK = GpdEndo (G ⨾₀ (H ⨾₀ K))
    source = ⊗pentagon-source .F-ob (F , G , H , K)
    target = ⊗pentagon-target .F-ob (F , G , H , K)
    left = ⊗pentagonₗ .N-ob (F , G , H , K)
    right = ⊗pentagonᵣ .N-ob (F , G , H , K)
    module L = GpdEndoTrans {F = source} {target} left
    module R = GpdEndoTrans {F = source} {target} right

  opaque
    unfolding compWild _⨾₀_ _⨾₁_ GpdEndo.str unfoldF foldF unfoldT foldT
      foldET GpdEndoTrans.unfoldET idPseudonatTrans compPseudonatTrans
      Assoc.⊗assoc Assoc.⊗assoc-ob LU2C.str foldC
    -- TODO: check vibe
    component : L.N-ob ≡ R.N-ob
    component i X x =
      K.str .F-id {H.F₀ (G.F₀ (F.F₀ X))} i (GHK.str .F-id {F.F₀ X} i x)

  private module Naturality {x y : WildCat.ob HGpdWC} (f : HGpdWC [ x , y ]) where
    private
      Fx = F.F₀ x
      Fy = F.F₀ y
      GFx = G.F₀ Fx
      GFy = G.F₀ Fy
      HGFx = H.F₀ GFx
      HGFy = H.F₀ GFy
      Ff = F.str .F-hom {x} {y} f
      HGFf = H.str .F-hom {GFx} {GFy} (G.str .F-hom {Fx} {Fy} Ff)
      Kf = K.str .F-hom {HGFx} {HGFy} HGFf
      sₓ = GHK.str .F-hom {Fx} {Fx} id
      sᵧ = GHK.str .F-hom {Fy} {Fy} id
      tₓ = K.str .F-hom {HGFx} {HGFx} id
      tᵧ = K.str .F-hom {HGFy} {HGFy} id
      A = fst (K.F₀ HGFx)
      B = fst (K.F₀ HGFy)
      A′ = fst (GHK.F₀ Fx)
      B′ = fst (GHK.F₀ Fy)
      p = GHK.str .F-seq {Fx} {Fy} {Fy} Ff id
      q = GHK.str .F-seq {Fx} {Fx} {Fy} id Ff
      r = K.str .F-seq {HGFx} {HGFy} {HGFy} HGFf id
      s = K.str .F-seq {HGFx} {HGFx} {HGFy} id HGFf
      rr = refl {x = Kf} ∙ refl
      actualL = L.N-hom {x} {y} f
      actualR = R.N-hom {x} {y} f

    opaque
      unfolding compWild _⨾₀_ GpdEndo.str unfoldF foldF
      -- TODO: check vibe
      algebra : Σ PathFrame Fill
      algebra =
        let
          l : Path (A → B) (λ z → tᵧ (sᵧ (Kf z))) (λ z → Kf (tₓ (sₓ z)))
          l = cong (λ (g : A′ → B′) (z : A) → tᵧ (g z)) ((sym p ∙ refl ∙ q) ∙ refl)
            ∙ cong (λ (g : A → B) (z : A) → g (sₓ z)) (refl ∙ ((sym r ∙ refl ∙ s) ∙ refl))
          sq : Square {A = A → B} l rr
            (λ i z → K.str .F-id {HGFy} i (GHK.str .F-id {Fy} i (Kf z)))
            (λ i z → Kf (K.str .F-id {HGFx} i (GHK.str .F-id {Fx} i z)))
          sq = cancel-mapped-ids
            {A = K.F₀ HGFx .fst} {B = K.F₀ HGFy .fst}
            {f = Kf} {a = sₓ} {a′ = tₓ} {b = sᵧ} {b′ = tᵧ}
            {p = (sym p ∙ refl ∙ q) ∙ refl} {q = (sym r ∙ refl ∙ s) ∙ refl}
            (GHK.str .F-id {Fx}) (GHK.str .F-id {Fy})
            (K.str .F-id {HGFx}) (K.str .F-id {HGFy})
            (mapped-id (G ⨾₀ (H ⨾₀ K)) {Fx} {Fy} Ff)
            (mapped-id K {HGFx} {HGFy} HGFf)
        in packFrame sq

    private
      -- TODO: check vibe
      actual : PathFrame
      actual = record
        { family = λ i → GpdEndo.str source .F-hom {x} {y} f ⋆ component i y
            ≡ component i x ⋆ GpdEndo.str target .F-hom {x} {y} f
        ; first = actualL ; last = actualR
        }

    opaque
      unfolding compWild _⨾₀_ _⨾₁_ GpdEndo.str unfoldF foldF unfoldT foldT
        foldET GpdEndoTrans.unfoldET idPseudonatTrans compPseudonatTrans
        Assoc.⊗assoc Assoc.⊗assoc-ob LU2C.str foldC component algebra
      -- TODO: check vibe
      frameβ : algebra .fst ≡ actual
      frameβ = refl

    -- TODO: check vibe
    path : Fill actual
    path = subst Fill frameβ (algebra .snd)

  opaque
    -- TODO: check vibe
    pentagon-ob : left ≡ right
    pentagon-ob =
      endoTransPath {F = source} {target} {α = left} {β = right}
        (makeNatTransPath {α = L.str} {β = R.str} component
          λ {x} {y} f → Naturality.path {x} {y} f)
-- END VIBE
