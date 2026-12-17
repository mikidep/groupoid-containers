-- BEGIN VIBE
open import Cubical.LU2C.Base using (_[_,_]; module Not2C)
open import Cubical.WildCat.FullSub using (⟨_⟩)
open import Cubical.LU2C.Pseudofunctor using (Pseudofunctor)
-- END VIBE
open import Cubical.Foundations.Prelude

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Object (ℓ : Level) where

open import Cubical.Foundations.Function

open import Cubical.WildCat.Functor
open import Cubical.WildCat.Instances.Types using (TypeCat)
import Cubical.WildCat.AsLU2C.Notation (TypeCat ℓ) as GroupoidMaps

open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.GpdEndo.Constructions ℓ

open import Cubical.WildCat.Instances.GpdEndo ℓ
open import Cubical.WildCat.Functor.Instances.GpdEndoComp ℓ
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Coherence ℓ using (componentPath)
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure ℓ
open import Cubical.WildCat.Monoidal.Definition.Endpoints MonoidalStrGpdEndo
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc ℓ as Assoc
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Pasting ℓ
-- END VIBE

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
    open F using (F₁)
    open G using () renaming (F₁ to G₁)
    open H using () renaming (F₁ to H₁)
    open K using () renaming (F₁ to K₁)
    source = ⊗pentagon-source .F-ob (F , G , H , K)
    target = ⊗pentagon-target .F-ob (F , G , H , K)
    left = ⊗pentagonₗ .N-ob (F , G , H , K)
    right = ⊗pentagonᵣ .N-ob (F , G , H , K)
    module L = GpdEndoTrans {F = source} {target} left
    module R = GpdEndoTrans {F = source} {target} right

  opaque
    unfolding compWild _⨾₁_
      Assoc.⊗assoc Assoc.⊗assoc-ob
    -- TODO: check vibe
    component : L.N-ob ≡ R.N-ob
    component i X x =
      K.str .F-id {H.F₀ (G.F₀ (F.F₀ X))} i (GHK.str .F-id {F.F₀ X} i x)

  private module Naturality {x y : hGpd} (f : HGpd [ x , y ]) where
    private
      Fx = F.F₀ x
      Fy = F.F₀ y
      GFx = G.F₀ Fx
      GFy = G.F₀ Fy
      HGFx = H.F₀ GFx
      HGFy = H.F₀ GFy
      Ff = F₁ f
      HGFf = H₁ (G₁ Ff)
      Kf = K₁ HGFf
      sₓ = GHK.str .F-hom {Fx} {Fx} id
      sᵧ = GHK.str .F-hom {Fy} {Fy} id
      tₓ = K.str .F-hom {HGFx} {HGFx} id
      tᵧ = K.str .F-hom {HGFy} {HGFy} id
      A = ⟨ K.F₀ HGFx ⟩
      B = ⟨ K.F₀ HGFy ⟩
      A′ = ⟨ GHK.F₀ Fx ⟩
      B′ = ⟨ GHK.F₀ Fy ⟩
      p = GHK.F-seq Ff id
      q = GHK.F-seq id Ff
      r = K.F-seq HGFf id
      s = K.F-seq id HGFf
      rr = refl {x = Kf} ∙ refl

    opaque
      unfolding _⨾₀_ Pseudofunctor.str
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
            {A = ⟨ K.F₀ HGFx ⟩} {B = ⟨ K.F₀ HGFy ⟩}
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
      actual = record where
        family = λ i → GpdEndo.F₁ source f ⋆ component i y
          ≡ component i x ⋆ GpdEndo.F₁ target f
        first = L.N-hom {x} {y} f
        last = R.N-hom {x} {y} f

    opaque
      unfolding compWild _⨾₁_
        Assoc.⊗assoc Assoc.⊗assoc-ob component algebra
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
      componentPath {F = source} {G = target} {α = left} {β = right}
        component λ {x} {y} f → Naturality.path {x} {y} f
-- END VIBE
