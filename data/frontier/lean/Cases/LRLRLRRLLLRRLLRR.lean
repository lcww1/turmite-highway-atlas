import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLRRLLLRRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨31,915,11,12⟩,0xffdffbfffffff9ff3fe7bc7f9fe3e0180,⟨[.left,.right,.left,.right,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.right,.right],by decide⟩,(1,3)⟩
def clock : Nat := 947961858
def period : Nat := 218

def a0 : Packed := ⟨(35,917),.north,0x1010000000000000000010300000000000000000104030000000000010101040705000000000104000404070a000000010303040403060a0000000102010202050b00000000000002050000000000000000010300000000000000⟩
def a64 : Packed := ⟨(33,921),.south,0x101000000000000000001040402020100000000010303040605000000000001020103070400000000000101030608060000000001040005070a0b000000010303040505080b0000000102010203060b00000000000002050000000000000000010300000000000000⟩
def a128 : Packed := ⟨(35,919),.south,0x1010000000000000000010303010000000000000104030304010000000001040705040401000000010303070a060000000000010202050a060000000000010104080a070000000001040006090b0b000000010303040606080b0000000102010203060b00000000000002050000000000000000010300000000000000⟩
def a192 : Packed := ⟨(39,917),.north,0x1010000000000000000010303010000000000000104030304010000010101040705040401000104040404070a060000010303040403060a0600000102010202050a0b0700000000020500080c0c0b000000010304050707080b0000000103040403060b00000000000306060000000000000000020400000000000000⟩
def a218 : Packed := ⟨(36,920),.north,0x1010000000000000000010303010000000000000104030304010000010101040705040401000104040404070a060000010303040403060a0600000102010202050b0c0700000000020500090d0d0c000000010304050808090c0000010305050504070c00000001020407070000000000000000020400000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a218 26 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a218 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a218 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLRRLLLRRLLRR
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLLRRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLLRRLLRR.blank_if_entry
