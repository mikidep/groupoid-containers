-- BEGIN VIBE
open import Cubical.WildCat.FullSub using (⟨_⟩)
-- END VIBE
open import Cubical.Foundations.Prelude

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Hom (ℓ : Level) where

open import Cubical.WildCat.Functor
open import Cubical.WildCat.Instances.Types using (TypeCat)
import Cubical.WildCat.AsLU2C.Notation (TypeCat ℓ) as GroupoidMaps

open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.GpdEndo.Constructions ℓ

open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Pasting ℓ
-- END VIBE

open import Prelude.Shapes.PathPasting
open import Cubical.WildCat.Base using (WildCat)

open WildFunctor
open GroupoidMaps using (_◃_; _▹_; _⋆_; id)

-- BEGIN VIBE
module Hom {F F′ G G′ H H′ K K′ : GpdEndo}
  (α : GpdEndoTrans F F′) (β : GpdEndoTrans G G′)
  (γ : GpdEndoTrans H H′) (δ : GpdEndoTrans K K′) where
  private
    module F = GpdEndo F
    module F′ = GpdEndo F′
    module G = GpdEndo G
    module G′ = GpdEndo G′
    module H = GpdEndo H
    module H′ = GpdEndo H′
    module K = GpdEndo K
    module K′ = GpdEndo K′
    open G using () renaming (F₁ to G₁)
    open H using () renaming (F₁ to H₁)
    open K using () renaming (F₁ to K₁)
    module α = GpdEndoTrans α
    module β = GpdEndoTrans β
    module γ = GpdEndoTrans γ
    module δ = GpdEndoTrans δ
    module GHK = GpdEndo (G ⨾₀ (H ⨾₀ K))
    module G′H′K′ = GpdEndo (G′ ⨾₀ (H′ ⨾₀ K′))

  opaque
    unfolding _⨾₁_
    -- TODO: check vibe
    algebra : (X : hGpd) → Σ[ s ∈ PastingFrame ] Fill (evalFrame s)
    algebra X =
      let
        FX = F.F₀ X
        F′X = F′.F₀ X
        GFX = G.F₀ FX
        GF′X = G.F₀ F′X
        G′F′X = G′.F₀ F′X
        HGF = H.F₀ GFX
        HGF′ = H.F₀ GF′X
        HG′F′ = H.F₀ G′F′X
        H′G′F′ = H′.F₀ G′F′X
        a = α.N-ob X
        b = β.N-ob F′X
        c = γ.N-ob G′F′X
        d = δ.N-ob H′G′F′
        Ga = G₁ a
        Ha = H₁ Ga
        Hb = H₁ b
        Hab = H₁ (Ga ⋆ b)
        KHa = GHK.F₁ a
        Kc = K₁ c
        H-comparison = H.F-seq Ga b

        ψ : GpdEndoTrans (G ⨾₀ (H ⨾₀ K)) (G′ ⨾₀ (H′ ⨾₀ K′))
        ψ = β ⨾₁ (γ ⨾₁ δ)
        module ψ = GpdEndoTrans ψ
        ψ₀ = ψ.N-ob F′X
        ψ□ = ψ.N-hom {x = F′X} {y = F′X} id
        ψ′₀ = K₁ (Hb ⋆ c) ⋆ d
        Kξ₀ = K₁ (Ha ⋆ (Hb ⋆ c))
        Kξ′₀ = K₁ (Hab ⋆ c)

        u = GHK.str .F-id {FX}
        u′ = G′H′K′.str .F-id {F′X}
        v = K.str .F-id {HGF}
        v′ = K′.str .F-id {H′G′F′}
        u₀ = GHK.str .F-hom {FX} {FX} id
        v₁ = K′.str .F-hom {H′G′F′} {H′G′F′} id

        head-seq = GHK.F-seq a id
        head-first = head-seq ▹ ψ₀ ∙ KHa ◃ ψ□
        head-last = GHK.F-seq id a ▹ ψ′₀
        head-mid = KHa ◃ sym (K.F-seq Hb c) ▹ d

        tail-seq = K.F-seq (Ha ⋆ (Hb ⋆ c)) id
        tail-first = tail-seq ▹ d ∙ Kξ₀ ◃ δ.N-hom {x = H′G′F′} {y = H′G′F′} id
        tail-last = K.F-seq id (Hab ⋆ c) ▹ d
        tail-mid = cong (K.str .F-hom {HGF} {H′G′F′}) (sym H-comparison ▹ c) ▹ d
        mid = sym (K.F-seq Ha (Hb ⋆ c)) ▹ d
        first-right = sym (cong (K.str .F-hom {HGF} {HG′F′}) H-comparison
          ∙ K.F-seq Ha Hb) ▹ (Kc ⋆ d)
        second-right = sym (K.F-seq Hab c) ▹ d

        -- TODO: check vibe
        frame : PastingFrame
        frame = record where
          A = ⟨ K.F₀ HGF ⟩ → ⟨ K′.F₀ H′G′F′ ⟩
          a₀₀ = (KHa ⋆ ψ₀) ⋆ (u′ i0 ⋆ v′ i0)
          a₀₁ = (u i0 ⋆ v i0) ⋆ (Kξ′₀ ⋆ d)
          a₁₀ = KHa ⋆ ψ₀
          a₁₁ = Kξ′₀ ⋆ d
          top = reverse-edge (edge refl)
              ◇ (reverse-edge (edge (head-first ▹ v₁))
                ◇ edge refl ◇ edge (head-mid ▹ v₁) ◇ edge ((head-last ∙ refl) ▹ v₁))
              ◇ edge refl
              ◇ (reverse-edge (edge refl) ◇ edge (u₀ ◃ mid ▹ v₁) ◇ edge refl
                ◇ (reverse-edge (edge (u₀ ◃ tail-first))
                  ◇ edge refl ◇ edge (u₀ ◃ tail-mid) ◇ edge (u₀ ◃ (tail-last ∙ refl)))
                ◇ reverse-edge (edge refl))
              ◇ reverse-edge (edge refl)
          bottom = reverse-edge (edge refl) ◇ edge first-right ◇ edge refl
              ◇ edge second-right ◇ reverse-edge (edge refl)
          lhs = λ i → (KHa ⋆ ψ₀) ⋆ (u′ i ⋆ v′ i)
          rhs = λ i → (u i ⋆ v i) ⋆ (Kξ′₀ ⋆ d)

        -- TODO: check vibe
        pointwise : Fill (evalFrame frame)
        pointwise = paste-pentagon
          {f = KHa ⋆ ψ₀} {g = KHa ⋆ ψ′₀} {h = Kξ₀ ⋆ d} {k = Kξ′₀ ⋆ d}
          {u₀ = u i0} {v₀ = v i0} {u₁ = u′ i0} {v₁ = v′ i0}
          u u′ v v′
          (sym head-first)
          head-mid (head-last ∙ refl)
          (sym tail-first)
          tail-mid (tail-last ∙ refl)
          mid head-mid tail-mid
          (tensor-unit-square
            {a = u i0} {b = GHK.str .F-hom {F′X} {F′X} id} {c = u′ i0}
            {f = KHa} {g = ψ₀} {h = KHa ⋆ ψ′₀}
            head-seq ψ□ head-mid head-last u (GHK.str .F-id {F′X}) u′
            (cong (_▹ ψ′₀) (GHK.F-IdL {x = FX} {y = F′X} a))
            (GHK.F-IdR {x = FX} {y = F′X} a) (ψ.N-hom-id {x = F′X}))
          (tensor-unit-square
            {a = v i0} {b = K.str .F-hom {H′G′F′} {H′G′F′} id} {c = v′ i0}
            {f = Kξ₀} {g = d} {h = Kξ′₀ ⋆ d}
            tail-seq (δ.N-hom {x = H′G′F′} {y = H′G′F′} id)
            tail-mid tail-last v (K.str .F-id {H′G′F′}) v′
            (cong (_▹ d) (K.F-IdL {x = HGF} {y = H′G′F′} (Hab ⋆ c)))
            (K.F-IdR {x = HGF} {y = H′G′F′} (Ha ⋆ (Hb ⋆ c)))
            (δ.N-hom-id {x = H′G′F′}))
          (pentagon-core-whiskered K {x = HGF} {y = HGF′} {z = HG′F′} {w = H′G′F′}
            Ha Hb c {m = Hab} H-comparison d)
      in frame , pointwise
-- END VIBE
