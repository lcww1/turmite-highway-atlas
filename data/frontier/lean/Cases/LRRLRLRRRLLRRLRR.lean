import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRRLLRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨681,-12,9,10⟩,0x3f9ffffffffdfeff3f9fe03,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.right,.left,.left,.right,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 638144412
def period : Nat := 188

def a0 : Packed := ⟨(682,-12),.north,0x101010101010000000103020202020400000102040403030000000102050604040000000103040609080000000101050b0d0c00000000000509090d0f000000000000000002⟩
def a64 : Packed := ⟨(686,-10),.north,0x101010101010000000103030302020400000103070603030000000307090806050000000307070b0e0900000001010710110d0000000001060a0a0e10000000000000000103⟩
def a128 : Packed := ⟨(686,-8),.north,0x1010101010303010001030303030405020001030404040203050001030508060303000000050a0b0906050000000509080c0e0900000103020710110d0000010101060a0a0e10000000000000000103⟩
def a188 : Packed := ⟨(684,-10),.north,0x101010101010000000103020202020403010102040403030506020102050604040304050103040609080604000101050b0d0c09060000000509090d0f0a00000103020710120e0000010101060b0b0e10000000000000000103⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a188 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a188 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a188 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRRRLLRRLRR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRRLLRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRRLLRRLRR.blank_if_entry
