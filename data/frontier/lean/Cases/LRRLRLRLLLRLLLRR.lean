import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRLLLRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1127,3130,13,9⟩,0x7ffdfffffdffe3ff3ff8dfc07e01e,⟨[.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 60419088822
def period : Nat := 280

def a0 : Packed := ⟨(-1117,3133),.north,0x10202020202020202010000000305050504040404040200000000000b0a05040404040200000000000e0907050505040200000000000a0400080706040200000000000000000007050603000000000000000000000807030000⟩
def a64 : Packed := ⟨(-1125,3131),.south,0x101010101010000010202030403030303030100000305050807040404040301000000000c0c06040405050301000000010f0907050507060301000000000a0400080807050502000000000000000008070806020000000000000000000a09040100⟩
def a128 : Packed := ⟨(-1125,3133),.south,0x1010101010101010000000000010303030303030100010202030404040404040301000305050807040404050503010000000c0c06040405070603010000010f0907050508070403010000000a0400080808070804000000000000000008070a09030000000000000000000a09040100⟩
def a192 : Packed := ⟨(-1123,3133),.south,0x1020202020202010000000001040504040404040200010202040808050404040402000305050808070705050504020000000c0c06040708070604020000010f0907050609070506030000000a0400080808070807030000000000000008070a09040100000000000000000a09040100⟩
def a256 : Packed := ⟨(-1119,3135),.south,0x10202020202020202010101000305050504040404040201030407080808050404040402000407080c0a070705050504020000000d100904070807060402000001110b0807080a070506030000000b05000a0a08070807030000000000000008070a09040100000000000000000a09040100⟩
def a280 : Packed := ⟨(-1119,3135),.north,0x102020202020202020101010003050505040404040402010304090b0b0a0504040404020004070a100e090705050504020000000d110a04070807060402000001110b0807080a070506030000000b05000a0a08070807030000000000000008070a09040100000000000000000a09040100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRLLLRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLLLRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLLLRLLLRR.blank_if_entry
