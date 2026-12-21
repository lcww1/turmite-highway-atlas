import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨448,-793,11,11⟩,0xc03d87f0fe1ff3fe7ffffffffffffc,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.left,.right,.right,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 2055192796
def period : Nat := 276

def a0 : Packed := ⟨(452,-784),.south,0x100000000000000000000010500070a000000000000010507090d0000000000000103070b0a0000000000000103070806080d0000000001040404070b0a000000000102040407080606050000000102040303040201000000000101010101010000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(454,-788),.south,0x100000000000000000000010500080b0000000000000106090b0e0000000000000205090d0b0000000000000205090a07090e0000000002050505080d0b0000000002030404080a0808060000000203050505070502000000000202020202020000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(456,-788),.north,0x100000000000000000000010500080b0000000000000106090b0e0000000000000205090d0b00000000000002070b0a07090e0000000002070806080d0b00000001040404070b0b09080600010204040708080a0602000001020403030505040100000001010101010101010000000000000000000000⟩
def a192 : Packed := ⟨(456,-786),.south,0x100000000000000000000020600080b0000000000020407090b0e00000000000205060a0e0b00000000000204080d0b07090e0000000204080a07090e0b00000002050505080d0d0a08060002030404080a0a0b0602000002030505050605040100000002020202010101010000000000000000000000⟩
def a256 : Packed := ⟨(458,-788),.north,0x100000000000000000000020600080b0000000000020407090b0e00000000000408070a0e0b00000000000407090d0b07090e00000002070b0a07090e0b00000103070806080d0d0a080601040404070b0a0a0b0602010204040708060605040100010204030304020101010000010101010101000000⟩
def a276 : Packed := ⟨(454,-786),.south,0x10200000000000000000102040700080b00000000010405080a0b0e00000000010508070a0e0b00000000010507090d0b07090e00000103070b0a07090e0b00000103070806080d0d0a080601040404070b0a0a0b0602010204040708060605040100010204030304020101010000010101010101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a276 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a276 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a276 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRLRL.blank_if_entry
